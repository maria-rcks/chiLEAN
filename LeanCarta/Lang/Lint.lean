import LeanCarta.Lang.Test
import LeanCarta.Const
/-!
# Linting a Chilean constitutional reform bill (`#lint`)

`#lint B` inspects the Constitution as bill `B` would leave it and reports:
* **dangling**: words the bill inserts naming a missing `artículo N` / `N bis`, or existing references broken by striking an article
* **left behind**: a substantial phrase replaced in one article that still stands untouched in another
* **duplicate**: a numeral (`N° k` / `k°.-`) inserted where the article already has one
* **quorum**: Art. 127 quorum classification (4/7 under Ley 21.481, noting whether the article lies in a historically 2/3 super-entrenched Chapter: I, III, VIII, XI, XII, XV)
-/
open Lean Elab Command Meta Term

namespace Carta

inductive LintFinding
  | dangling (article target : String)
  | leftBehind (sec phrase article : String)
  | duplicate (article number : String)
  | quorum (article why : String)
  deriving Repr, BEq

instance : ToString LintFinding where
  toString
    | .dangling a t => s!"dangling     artículo {a} apunta a {t}, que no existirá"
    | .leftBehind c p a => s!"left behind  cláusula {c} reemplaza \"{p}\", pero artículo {a} aún lo dice"
    | .duplicate a n => s!"duplicate    artículo {a} tendría dos numerales {n}"
    | .quorum a w => s!"quorum       artículo {a}: {w}"

def stripToken (s : String) : String :=
  String.ofList (s.toList.takeWhile fun c => c.isDigit)

/-- Normalize Spanish article mentions ("artículo 19", "artículo 19°", "artículos 19 y 20", "artículo 37 bis"). -/
partial def namedArticles (s : String) : Array String := Id.run do
  let norm := (((s.replace "\n" " ").replace "," " ").replace ";" " ").replace "." " "
  let ws := (norm.splitOn " ").filter (· != "") |>.toArray
  let mut out := #[]
  let mut i := 0
  while i < ws.size do
    let wlo := ws[i]!.toLower
    if wlo == "artículo" || wlo == "articulo" || wlo == "artículos" || wlo == "articulos" then
      let mut j := i + 1
      while j < ws.size do
        let tok := ws[j]!
        let d := stripToken tok
        if d != "" && d.front.isDigit then
          if j + 1 < ws.size && ws[j + 1]!.toLower == "bis" then
            out := out.push (d ++ "bis")
            j := j + 2
          else
            out := out.push d
            j := j + 1
        else if #["y", "o", "al", "a", "del", "artículo", "articulo"].contains tok.toLower then
          j := j + 1
        else break
      i := j
    else
      i := i + 1
  return out

/-- Historical 2/3 super-entrenched Chapters under Art. 127 before Ley 21.481 (2022-08-23), now 4/7. -/
def quorumNote (id : String) : Option String :=
  let digits := stripToken id
  let n := digits.toNat?.getD 0
  if 1 ≤ n && n ≤ 9 then
    some "Capítulo I (Bases de la Institucionalidad) — 4/7 vigente (Ley 21.481); históricamente 2/3"
  else if 19 ≤ n && n ≤ 23 then
    some "Capítulo III (Derechos y Deberes) — 4/7 vigente (Ley 21.481); históricamente 2/3"
  else if 92 ≤ n && n ≤ 94 then
    some "Capítulo VIII (Tribunal Constitucional) — 4/7 vigente (Ley 21.481); históricamente 2/3"
  else if 101 ≤ n && n ≤ 105 then
    some "Capítulo XI (Fuerzas Armadas, de Orden y Seguridad) — 4/7 vigente (Ley 21.481); históricamente 2/3"
  else if 106 ≤ n && n ≤ 107 then
    some "Capítulo XII (Consejo de Seguridad Nacional) — 4/7 vigente (Ley 21.481); históricamente 2/3"
  else if 127 ≤ n && n ≤ 161 then
    some "Capítulo XV (Reforma de la Constitución) — 4/7 vigente (Ley 21.481); históricamente 2/3"
  else
    none

unsafe def evalAllUnsafe (e : Expr) : MetaM (List (String × Option String)) := do
  let ty ← mkAppM ``List #[← mkAppM ``Prod #[mkConst ``String, ← mkAppM ``Option #[mkConst ``String]]]
  evalExpr (List (String × Option String)) ty e

@[implemented_by evalAllUnsafe] opaque evalAll (e : Expr) : MetaM (List (String × Option String))

def wordsOn (as : List Article) (d : Day) : List (String × Option String) :=
  as.map fun a => (a.id, (a.on d).map Text.words)

def lint (r : BillRecord) : CommandElabM (Array LintFinding) := do
  let (old, new) ← liftTermElabM do
    let d := mkNatLit r.day
    let ch := Lean.mkConst (r.name ++ `changed)
    return (← evalAll (← mkAppM ``wordsOn #[Lean.mkConst ``constitution, d]),
            ← evalAll (← mkAppM ``wordsOn #[ch, d]))
  let code := old.filter (fun x => !(new.any (·.1 == x.1))) ++ new
  let alive := fun (n : String) => code.any (fun x => x.1 == n && x.2.isSome)
  let before := fun (n : String) => old.any (fun x => x.1 == n && x.2.isSome)
  let mut out : Array LintFinding := #[]
  -- new words naming a missing article
  for (_, k, o, w) in r.steps do
    let id := (k.toString.drop 1).toString
    for n in namedArticles w do
      unless alive n || (namedArticles o).contains n do
        out := out.push (.dangling id s!"artículo {n}")
  -- old references broken by striking an article
  for (id, t) in code do
    if let some t := t then
      for n in namedArticles t do
        if before n && !alive n then
          out := out.push (.dangling id s!"artículo {n}")
  -- substantial phrase replaced in one article but left behind elsewhere
  for (c, _, o, w) in r.steps do
    if (o.splitOn " ").length ≥ 8 && w != "" then
      for (id, t) in code do
        if let some t := t then
          if (t.splitOn o).length > 1 then
            let snippet := if o.length > 90 then (o.take 87).toString ++ "..." else o
            out := out.push (.leftBehind c snippet id)
  -- duplicate numbered paragraph ("1°.-", "2°.-", etc.)
  for (_, k, _, w) in r.steps do
    let id := (k.toString.drop 1).toString
    let trimmed := w.trimAsciiStart.toString
    let d := stripToken trimmed
    let m1 := d ++ "°.-"
    let m2 := d ++ "º.-"
    let marker : Option String :=
      if d == "" then none
      else if trimmed.startsWith m1 then some m1
      else if trimmed.startsWith m2 then some m2
      else none
    if let some mk := marker then
      if let some (some t) := (new.find? (·.1 == id)).map (·.2) then
        let c1 := (t.splitOn ("\n" ++ mk)).length
        let c2 := if t.startsWith mk then 1 else 0
        if c1 + c2 > 2 then
          out := out.push (.duplicate id mk)
  -- Art. 127 quorum / historical supermajority check
  for (id, _) in new do
    if let some w := quorumNote id then
      out := out.push (.quorum id w)
  return out.foldl (fun a x => if a.contains x then a else a.push x) #[]

elab "#lint " b:ident : command => do
  let some r := (billExt.getState (← getEnv)).find? (fun r =>
      r.name == b.getId || r.name.isSuffixOf b.getId || b.getId.isSuffixOf r.name)
    | throwErrorAt b "no bill named {b.getId}"
  let fs ← lint r
  logInfo (m!"{r.title}\n{r.steps.size} clauses fit the text. {fs.size} findings" ++
    (if fs.isEmpty then m!"" else m!"\n" ++ MessageData.joinSep (fs.toList.map (fun f => m!"  {toString f}")) m!"\n"))

end Carta
