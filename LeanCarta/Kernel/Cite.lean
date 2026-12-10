import LeanCarta.Kernel.Syntax
import LeanCarta.Kernel.History
/-!
# Quotations that cannot be wrong

    cite soberania : a5 at 19890817 says "derechos esenciales que emanan de la naturaleza humana"

elaborates to a kernel-checked theorem (`decide +kernel`) proving those exact
UTF-8 bytes stood in Article 5 on 17 August 1989. If they did not, the file
fails to compile.
-/
open Lean Elab Command Meta Term

namespace Carta

/-- The words `q` stand in article `a` on day `d`. -/
def Says (a : Article) (d : Day) (q : Text) : Prop :=
  ∃ t i, a.on d = some t ∧ t.has i q = true

def saysAt (a : Article) (d : Day) (i : Nat) (q : Text) : Bool :=
  match a.on d with | some t => t.has i q | none => false

theorem says_of_at {a : Article} {d : Day} {i : Nat} {q : Text} (h : saysAt a d i q = true) :
    Says a d q := by
  unfold saysAt at h
  split at h
  · rename_i t ht; exact ⟨t, i, ht, h⟩
  · cases h

theorem Says.bytes {a : Article} {d : Day} {q : Text} (h : Says a d q) :
    ∃ t i, a.on d = some t ∧ (t.bytes.drop i).take q.len = q.bytes := by
  obtain ⟨t, i, h1, h2⟩ := h
  exact ⟨t, i, h1, Text.has_sound h2⟩

def findBytes (hay needle : ByteArray) : Option Nat := Id.run do
  if needle.size > hay.size then return none
  for i in [0:hay.size - needle.size + 1] do
    let mut ok := true
    for j in [0:needle.size] do
      if hay.get! (i + j) != needle.get! j then ok := false; break
    if ok then return some i
  return none

unsafe def evalWordsUnsafe (a d : Expr) : MetaM (Option String) := do
  let e ← mkAppM ``Option.map #[mkConst ``Text.words, ← mkAppM ``Article.on #[a, d]]
  evalExpr (Option String) (← mkAppM ``Option #[mkConst ``String]) e

@[implemented_by evalWordsUnsafe] opaque evalWords (a d : Expr) : MetaM (Option String)

syntax (name := citeCmd) (docComment)? "cite " ident " : " term:max " at " term:max " says " str : command

elab_rules : command
  | `($[$doc:docComment]? cite $n : $a at $d says $q) => do
    let pos ← liftTermElabM do
      let ae ← elabTermEnsuringType a (mkConst ``Article)
      let de ← elabTermEnsuringType d (mkConst ``Nat)
      synthesizeSyntheticMVarsNoPostponing
      let some w ← evalWords (← instantiateMVars ae) (← instantiateMVars de)
        | throwErrorAt a "there is no such article on that day"
      let some i := findBytes w.toUTF8 q.getString.toUTF8
        | throwErrorAt q "these words are not in the article on that day. It reads:\n{w}"
      return i
    let i := Syntax.mkNumLit (toString pos)
    elabCommand (← `($[$doc:docComment]? theorem $n : Says $a $d (law!$q) := says_of_at (i := $i) (by decide +kernel)))

end Carta
