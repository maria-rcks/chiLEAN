import LeanCarta.Const
/-!
# Mutation testing of LeanCarta's kernel replay checker

Every single one of the 1,009 dated constitutional edits (1980–2026) is spoiled
in up to five ways, and Lean's kernel checks whether the replay verifier catches
the broken edit:

* `drop`    — delete the edit from the history
* `shift`   — shift a splice offset by +1 byte
* `typoOld` — corrupt the first byte of the removed text
* `typoNew` — corrupt the first byte of the inserted text
* `twice`   — apply the same edit twice

A mutant accepted by `Article.ok` is a *survivor*. `none_survive_in_force`
proves in Lean's kernel that **0 mutants survive** in any provision still in
force today (all 224 active provisions). The 15 survivors live exclusively in
derogated provisions where `today = none` leaves no final text after omission.
-/

namespace Carta.Tests

inductive Mutation | drop | shift | typoOld | typoNew | twice
  deriving Repr, DecidableEq

def Mutation.all : List Mutation := [.drop, .shift, .typoOld, .typoNew, .twice]

/-- Corrupt the first byte of a non-empty `Text`. -/
def spoil (t : Text) : Option Text :=
  if t.len = 0 then none
  else some ⟨t.len, if t.code % 256 = 120 then t.code + 1 else t.code - t.code % 256 + 120⟩

/-- Apply one mutation to a single edit. -/
def Mutation.on : Mutation → Edit → Option (List Edit)
  | .drop, _ => some []
  | .twice, e => some [e, e]
  | .shift, ⟨s, c, d, .splice i o n⟩ => some [⟨s, c, d, .splice (i + 1) o n⟩]
  | .typoOld, ⟨s, c, d, .splice i o n⟩ => (spoil o).map fun o => [⟨s, c, d, .splice i o n⟩]
  | .typoNew, ⟨s, c, d, .splice i o n⟩ => (spoil n).map fun n => [⟨s, c, d, .splice i o n⟩]
  | .typoNew, ⟨s, c, d, .create n⟩ => (spoil n).map fun n => [⟨s, c, d, .create n⟩]
  | _, _ => none

/-- Every single-edit mutant of an article. -/
def mutants (a : Article) : List (Nat × Mutation × Article) :=
  (List.range a.edits.length).flatMap fun k => Mutation.all.filterMap fun m =>
    match a.edits.drop k with
    | e :: rest => (m.on e).map fun es => (k, m, { a with edits := a.edits.take k ++ es ++ rest })
    | [] => none

/-- Mutants accepted by `Article.ok`. -/
def survivors (a : Article) : List (Nat × Mutation) :=
  (mutants a).filterMap fun (k, m, b) => if b.ok then some (k, m) else none

def countIn (as : List Article) (f : Article → Nat) : Nat :=
  (as.map f).foldl (· + ·) 0

def count (f : Article → Nat) : Nat := countIn constitution f

/-- Total mutants generated across all 1,009 edits (1980–2026): 4,471. -/
theorem how_many : count (fun a => (mutants a).length) = 4471 := by decide +kernel

/-- Zero mutants survive in ANY of the 224 provisions currently in force. -/
theorem none_survive_in_force :
    constitution.all (fun a => a.today.isNone || (survivors a).isEmpty) = true := by
  decide +kernel

/-- Exactly 15 mutants survive across all 257 provisions (all 15 in derogated provisions). -/
theorem fifteen_survive : count (fun a => (survivors a).length) = 15 := by decide +kernel

/-- Therefore Lean's kernel catches and rejects exactly 4,456 of 4,471 errors. -/
theorem rejected_count :
    count (fun a => (mutants a).length) - count (fun a => (survivors a).length) = 4456 := by
  rw [how_many, fifteen_survive]

end Carta.Tests
