import LeanCarta.Kernel.Search
/-!
# Writing a Chilean constitutional reform bill (`bill`)

    bill VotoDieciseis "Reforma constitucional que rebaja la edad para sufragar a dieciséis años" at 20270101 where
      clause "único" in a13 replace "dieciocho años de edad" with "dieciséis años de edad"

Each clause applies to the text left by the preceding clauses. If the target
words are absent or appear more than once (without `within`), elaboration fails
with the exact nearest match. When accepted, Lean generates a namespace `B`
where every touched article `aN` is proved to fit (`aN_fits := by decide +kernel`),
so `#lint B` and `#test B` inspect the post-reform Constitution directly.
-/
open Lean Elab Command Meta Term

namespace Carta

/-- Default reference date for Charter tests: the latest official BCN edition. -/
def now : Day := edition

/-- Append edits to an article and compute the resulting text. -/
def Article.amend (a : Article) (es : List Edit) : Article :=
  { a with edits := a.edits ++ es, today := (replay (a.edits ++ es) 0 a.adopted).getD none }

/-- Every edit of the article fits in order. Proved by `decide +kernel` for every bill. -/
def Article.fits (a : Article) : Bool :=
  match replay a.edits 0 a.adopted with | some t => sameText t a.today | none => false

/-- Construct a brand-new article slot not yet in the Constitution. -/
def Article.fresh (id title : String) : Article :=
  { id, title, chapter := "", adopted := none, edits := [], today := none }

/-- Metadata recorded for `#lint` and `#test`. -/
structure BillRecord where
  name : Name
  title : String
  day : Nat
  /-- (clause label, article ident, removed text, inserted text) -/
  steps : Array (String × Name × String × String)
  /-- fully-qualified names of amended articles -/
  changed : Array Name
  deriving Inhabited

initialize billExt : SimplePersistentEnvExtension BillRecord (Array BillRecord) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := fun xs => xs.foldl (· ++ ·) #[]
  }

declare_syntax_cat billStep (behavior := both)
syntax "in " ident (&" within " str)? &" replace " str &" with " str : billStep
syntax "in " ident (&" within " str)? &" after " str &" insert " str : billStep
syntax "in " ident (&" within " str)? &" strike " str : billStep
syntax "in " ident &" add " str : billStep
syntax "in " ident &" substitute " str : billStep
syntax &"strike " ident : billStep
syntax &"create " ident str str : billStep
syntax billClause := &"clause " str billStep
syntax (docComment)? "bill " ident str " at " num " where" (ppLine billClause)+ : command

/-- Byte positions where `q` occurs in `s` starting at byte `lo`. -/
def occurrences (s q : String) (lo : Nat) : Array Nat := Id.run do
  let h := s.toUTF8
  let n := q.toUTF8
  let mut out := #[]
  if n.size = 0 || n.size > h.size then return out
  for i in [lo:h.size + 1 - n.size] do
    let mut ok := true
    for j in [0:n.size] do
      if h.get! (i + j) != n.get! j then ok := false; break
    if ok then out := out.push i
  return out

def bytesBetween (s : String) (i j : Nat) : String :=
  (String.fromUTF8? (s.toUTF8.extract i j)).getD ""

/-- Snippet of `s` sharing the longest UTF-8 byte prefix with `q`. -/
def nearest (s q : String) : String := Id.run do
  let h := s.toUTF8
  let n := q.toUTF8
  let mut best := (0, 0)
  for i in [0:h.size] do
    let mut k := 0
    while k < n.size && i + k < h.size && h.get! (i + k) == n.get! k do k := k + 1
    if k > best.1 then best := (k, i)
  bytesBetween s best.2 (min h.size (best.2 + best.1 + 50))

def attempt {α} (x : CoreM α) : CoreM (Option α) := do
  try return some (← x) catch _ => return none

structure BillState where
  text : Std.HashMap Name (Option String) := {}
  ops : Std.HashMap Name (Array (TSyntax `term)) := {}
  order : Array Name := #[]
  fresh : Std.HashMap Name (String × String) := {}
  steps : Array (String × Name × String × String) := #[]

elab_rules : command
  | `($[$doc:docComment]? bill $b $title at $day where $cs*) => do
    let ns ← getCurrNamespace
    let mut st : BillState := {}
    let d := day.getNat
    let src ← `(Source.instrument $title)
    for c in cs do
      let `(billClause| clause $sec $s) := c | throwUnsupportedSyntax
      let load (a : Ident) (st : BillState) : CommandElabM (Name × Option String × BillState) := do
        let key := a.getId
        if let some t := st.text[key]? then return (key, t, st)
        let t ← liftTermElabM do
          let e ← elabTermEnsuringType a (mkConst ``Article)
          evalWords (← instantiateMVars e) (mkNatLit d)
        return (key, t, { st with text := st.text.insert key t, order := st.order.push key })
      let edit (key : Name) (t : String) (i : Nat) (old new' : String) (st : BillState) : CommandElabM BillState := do
        let op ← `(Edit.mk $src $sec $(quote d) (Op.splice $(quote i) (law!$(quote old)) (law!$(quote new'))))
        let t' := bytesBetween t 0 i ++ new' ++ bytesBetween t (i + old.utf8ByteSize) t.utf8ByteSize
        return { st with
          text := st.text.insert key (some t')
          ops := st.ops.insert key ((st.ops.getD key #[]).push op)
          steps := st.steps.push (sec.getString, key, old, new')
        }
      let locate (a : Ident) (t : String) (w : Option (TSyntax `str)) (q : TSyntax `str) : CommandElabM Nat := do
        let mut lo := 0
        if let some w := w then
          match occurrences t w.getString 0 with
          | #[i] => lo := i
          | #[] => throwErrorAt w "clause {sec.getString}: article {a.getId} has no such words. Nearest: \"{nearest t w.getString}\""
          | xs => throwErrorAt w "clause {sec.getString}: these words appear in article {a.getId} {xs.size} times"
        match occurrences t q.getString lo with
        | #[] => throwErrorAt q "clause {sec.getString}: article {a.getId} has no such words. Nearest: \"{nearest t q.getString}\""
        | xs =>
          if xs.size > 1 && w.isNone then
            throwErrorAt q "clause {sec.getString}: these words appear in article {a.getId} {xs.size} times. Disambiguate with `within`"
          return xs[0]!
      let need (a : Ident) (t : Option String) : CommandElabM String := do
        let some t := t | throwErrorAt a "clause {sec.getString}: article {a.getId} does not exist on that day"
        return t
      match s with
      | `(billStep| in $a $[within $w]? replace $x with $y) =>
        let (k, t, s') ← load a st
        let t ← need a t
        st ← edit k t (← locate a t w x) x.getString y.getString s'
      | `(billStep| in $a $[within $w]? after $x insert $y) =>
        let (k, t, s') ← load a st
        let t ← need a t
        st ← edit k t ((← locate a t w x) + x.getString.utf8ByteSize) "" y.getString s'
      | `(billStep| in $a $[within $w]? strike $x) =>
        let (k, t, s') ← load a st
        let t ← need a t
        st ← edit k t (← locate a t w x) x.getString "" s'
      | `(billStep| in $a add $y) =>
        let (k, t, s') ← load a st
        let t ← need a t
        st ← edit k t t.utf8ByteSize "" y.getString s'
      | `(billStep| in $a substitute $y) =>
        let (k, t, s') ← load a st
        let t ← need a t
        st ← edit k t 0 t y.getString s'
      | `(billStep| strike $a) =>
        let (k, t, s') ← load a st
        let t ← need a t
        let op ← `(Edit.mk $src $sec $(quote d) Op.omit)
        st := { s' with
          text := s'.text.insert k none
          ops := s'.ops.insert k ((s'.ops.getD k #[]).push op)
          steps := s'.steps.push (sec.getString, k, t, "")
        }
      | `(billStep| create $a $t $y) =>
        let k := a.getId
        if (← liftCoreM <| attempt (realizeGlobalConstNoOverload a)).isSome || st.text.contains k then
          throwErrorAt a "clause {sec.getString}: article {k} already exists"
        let op ← `(Edit.mk $src $sec $(quote d) (Op.create (law!$y)))
        st := { st with
          text := st.text.insert k (some y.getString)
          ops := st.ops.insert k #[op]
          order := st.order.push k
          fresh := st.fresh.insert k ((k.toString.drop 1).toString, t.getString)
          steps := st.steps.push (sec.getString, k, "", y.getString)
        }
      | _ => throwUnsupportedSyntax
    let bn := b.getId
    elabCommand (← `(namespace $b))
    elabCommand (← `(/-- The day this bill takes effect. -/ def $(mkIdent `now) : Day := $day))
    let mut changed := #[]
    for k in st.order do
      let some ops := st.ops[k]? | continue
      let base ←
        if let some (id, t) := st.fresh[k]? then `(Article.fresh $(quote id) $(quote t))
        else pure (mkIdent (`_root_ ++ ns ++ k))
      elabCommand (← `(def $(mkIdent k) : Article := Article.amend $base [$ops,*]))
      elabCommand (← `(theorem $(mkIdent (k.appendAfter "_fits")) : Article.fits $(mkIdent k) = true := by decide +kernel))
      changed := changed.push (ns ++ bn ++ k)
    let ids := changed.map (fun n => (mkIdent (`_root_ ++ n) : TSyntax `term))
    elabCommand (← `($[$doc:docComment]? def $(mkIdent `changed) : List Article := [$ids,*]))
    elabCommand (← `(end $b))
    modifyEnv (billExt.addEntry · { name := ns ++ bn, title := title.getString, day := d, steps := st.steps, changed })

end Carta
