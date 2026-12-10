import LeanCarta.Kernel.Search
import LeanCarta.Const.CapituloXV
import LeanCarta.Const.Pre2005
/-!
# Amending the Chilean Constitution: Gödel's Loophole, Quorum Collapse, and Seat Thresholds

In 1980, Chile's original Article 118 placed an extraordinary double-Congress 2/3 lock
on Chapters I, VII, X, and XI — yet failed to list Chapter XIV (the amending chapter itself),
which Article 116 left amendable by 3/5. In 1989 (Ley 18.825), reformers repealed Article 118
and closed the self-amendment loophole by adding Chapter XIV (renumbered XV in 2005) to the
2/3 list in Article 127. In 2022 (Ley 21.481), Congress lowered the universal reform quorum
in Article 127 to 4/7 while leaving the presidential veto override in Article 128 at 2/3.

This file proves:
1. `stands_iff`: a doctrine of entrenched constitutional features survives every sequence of
   lawful amendments if and only if it protects the limit on amendment itself.
2. `two_step_quorum_collapse`: whenever the amending chapter's quorum `q_self < q_chap`,
   a coalition holding `q_self` votes cannot rewrite `chap` in one step yet can do so in
   two lawful steps; conversely, `self_lock_preserves` proves that locking `self` stops it.
3. Exact vote thresholds and blocking minorities for the Cámara de Diputados (155 seats)
   and Senado (50 seats) under 4/7, 3/5, and 2/3 supermajorities.
-/

namespace Carta.Amendment

/-! ## Verbatim textual anchors (`a127`, `a128`, `p118`) -/

/-- Original 1980 Art. 118 double-Congress lock on Chapters I, VII, X, and XI (omitting Chapter XIV). -/
cite p118_1980_lock : p118 at 19800811 says "Los proyectos de reforma que recaigan sobre los capítulos I, VII, X y XI de esta Constitución"

/-- Original 1980 Art. 116 general amendment quorum: 3/5. -/
cite a127_1980_three_fifths : a127 at 19800811 says "tres quintas partes de los diputados y senadores en ejercicio"

/-- 1989 reform (Ley 18.825) closed Gödel's loophole by locking Chapter XIV itself at 2/3. -/
cite a127_1989_two_thirds : a127 at 19890817 says "Si la reforma recayere sobre los capítulos I, III, VII, X, XI o XIV, necesitará, en cada Cámara, la aprobación de las dos terceras partes de los diputados y senadores en ejercicio."

/-- 2005 consolidation (Decreto 100) renumbered the locked chapters to I, III, VIII, XI, XII, and XV. -/
cite a127_2005_self_lock : a127 at 20050922 says "Si la reforma recayere sobre los capítulos I, III, VIII, XI, XII o XV, necesitará, en cada Cámara, la aprobación de las dos terceras partes de los diputados y senadores en ejercicio."

/-- 2022 reform (Ley 21.481) unified all constitutional amendments at 4/7 in Article 127. -/
cite a127_now_four_sevenths : a127 at 20260416 says "El proyecto de reforma necesitará para ser aprobado en cada Cámara el voto conforme de las cuatro séptimas partes de los diputados y senadores en ejercicio."

/-- Article 128 still requires 2/3 to override a total presidential veto (subject to plebiscite). -/
cite a128_total_veto_override : a128 at 20260416 says "insistieren en su totalidad por las dos terceras partes de los miembros en ejercicio de cada Cámara, el Presidente deberá promulgar dicho proyecto, a menos que consulte a la ciudadanía mediante plebiscito."

/-- Article 128 accepts partial presidential observations by 4/7. -/
cite a128_partial_veto_accept : a128 at 20260416 says "las observaciones se entenderán aprobadas con el voto conforme de las cuatro séptimas partes de los miembros en ejercicio de cada Cámara"

/-- Article 128 still requires 2/3 to insist over rejected partial presidential observations. -/
cite a128_partial_veto_override : a128 at 20260416 says "a menos que ambas Cámaras insistieren por los dos tercios de sus miembros en ejercicio"

/-- In 1980, the double-Congress entrenchment article (`p118`) never mentioned Chapter XIV. -/
theorem p118_forgot_chapter_xiv : p118.speaks 19800811 law!"XIV" = false := by decide +kernel

/-! ## Gödel's loophole for constitutional entrenchment (`stands_iff`) -/

variable {F : Type} [DecidableEq F]

abbrev Constitution (F : Type) := F → Bool
abbrev Doctrine (F : Type) := F → Bool

/-- An amendment from `c` to `c'` that respects doctrine `D` while `limit` stands. -/
def Lawful (limit : F) (D : Doctrine F) (c c' : Constitution F) : Prop :=
  c limit = true → ∀ f, D f = true → c f = true → c' f = true

/-- Finite sequence of lawful amendments. -/
inductive Reach (limit : F) (D : Doctrine F) : Constitution F → Constitution F → Prop
  | refl (c) : Reach limit D c c
  | step {a b c} : Reach limit D a b → Lawful limit D b c → Reach limit D a c

/-- Every feature standing. -/
def whole : Constitution F := fun _ => true

/-- No feature left standing. -/
def ruin : Constitution F := fun _ => false

/-- Doctrine `D` stands if no sequence of lawful amendments can ever remove a protected feature. -/
def Stands (limit : F) (D : Doctrine F) : Prop :=
  ∀ c, Reach limit D whole c → ∀ f, D f = true → c f = true

omit [DecidableEq F] in
/-- Protecting the limit on amendment is sufficient: every protected feature survives forever. -/
theorem stands_of_protects_limit {limit : F} {D : Doctrine F} (h : D limit = true) :
    Stands limit D := by
  intro c hc
  induction hc with
  | refl => intro f _; rfl
  | step _ hl ih => exact fun f hf => hl (ih limit h) f hf (ih f hf)

/-- Two-step collapse: if `limit` itself is unprotected, remove `limit` first, then remove everything. -/
theorem two_step {limit : F} {D : Doctrine F} (h : D limit = false) :
    Reach limit D whole ruin := by
  have one : Lawful limit D whole (fun f => decide (f ≠ limit)) := by
    intro _ f hf _
    have : f ≠ limit := by intro e; rw [e, h] at hf; cases hf
    simp [this]
  have two : Lawful limit D (fun f => decide (f ≠ limit)) ruin := by
    intro hl; simp at hl
  exact .step (.step (.refl _) one) two

/-- Step one leaves every protected feature untouched; only `limit` falls. -/
theorem first_step_looks_harmless {limit f : F} (hf : f ≠ limit) :
    (fun g => decide (g ≠ limit)) f = true := by simp [hf]

/-- **Gödel's loophole (`stands_iff`).** A non-empty entrenchment doctrine survives every sequence
of lawful amendments if and only if it entrenches the amending limit itself. -/
theorem stands_iff {limit : F} {D : Doctrine F} (something : ∃ f, D f = true) :
    Stands limit D ↔ D limit = true := by
  constructor
  · intro h
    cases hl : D limit with
    | true => rfl
    | false =>
      obtain ⟨f, hf⟩ := something
      exact absurd (h ruin (two_step hl) f hf) (by simp [ruin])
  · exact stands_of_protects_limit

/-- Chilean constitutional pillars tracked by entrenchment doctrines. -/
inductive Feature where
  | amendingChapter
  | basesInstitucionalidad
  | fundamentalRights
  | constitutionalCourt
  | armedForces
  | cosena
  deriving DecidableEq, Repr

open Feature

/-- 1980 Art. 118 protected Chapters I, VII, X, and XI, but left the amending chapter outside the lock. -/
def enclave1980 : Doctrine Feature := fun f => decide (f ≠ amendingChapter)

/-- 1989 Art. 116 (later Art. 127) closed the loophole by locking the amending chapter itself. -/
def locked1989 : Doctrine Feature := fun _ => true

theorem enclave1980_falls : ¬ Stands amendingChapter enclave1980 := by
  rw [stands_iff ⟨basesInstitucionalidad, rfl⟩]; decide

theorem locked1989_stands : Stands amendingChapter locked1989 :=
  stands_of_protects_limit rfl

/-! ## Two-step quorum collapse

Even without repealing entrenchment outright, if amending Article 127 (`self`) requires a lower
vote count `q_self` than amending a protected chapter `chap` (`q_chap`), a coalition with only
`q_self` votes can rewrite `chap` in two lawful steps: first amend `self` to lower `chap`'s quorum
to `q_self`, then amend `chap`. -/

/-- A charter mapping each chapter `c : C` to its required vote count and intactness flag. -/
structure Charter (C : Type) where
  quorum : C → Nat
  intact : C → Bool

/-- A coalition with `votes` may alter chapter `c`'s text when `s.quorum c ≤ votes`,
and may rewrite the quorum table when `s.quorum self ≤ votes`. -/
def QLawful {C : Type} (self : C) (votes : Nat) (s s' : Charter C) : Prop :=
  (∀ c, s'.intact c ≠ s.intact c → s.quorum c ≤ votes) ∧
  (∀ c, s'.quorum c ≠ s.quorum c → s.quorum self ≤ votes)

/-- Multi-step lawful constitutional reform under quorum rules. -/
inductive QReach {C : Type} (self : C) (votes : Nat) (s : Charter C) : Charter C → Prop
  | refl : QReach self votes s s
  | step {b c} : QReach self votes s b → QLawful self votes b c → QReach self votes s c

/-- One-step protection: when `q_self < q_chap`, a coalition holding `q_self` votes cannot directly
alter `chap` in a single lawful step. -/
theorem one_step_blocked {C : Type} {self chap : C} {s s' : Charter C}
    (hlt : s.quorum self < s.quorum chap) (hstep : QLawful self (s.quorum self) s s') :
    s'.intact chap = s.intact chap := by
  by_cases heq : s'.intact chap = s.intact chap
  · exact heq
  · have hle := hstep.1 chap heq
    omega

/-- **Two-step quorum collapse.** If `s.quorum self < s.quorum chap`, a coalition with only
`s.quorum self` votes can rewrite `chap` in two lawful steps: step 1 lowers `chap`'s quorum
via `self`; step 2 rewrites `chap`. -/
theorem two_step_quorum_collapse {C : Type} [DecidableEq C] {self chap : C} {s : Charter C}
    (hlt : s.quorum self < s.quorum chap) :
    ∃ s', QReach self (s.quorum self) s s' ∧ s'.intact chap = false := by
  let qSelf := s.quorum self
  let mid : Charter C := ⟨fun c => if c = chap then qSelf else s.quorum c, s.intact⟩
  let final : Charter C := ⟨mid.quorum, fun c => if c = chap then false else s.intact c⟩
  have h1 : QLawful self qSelf s mid := by
    refine ⟨?_, ?_⟩
    · intro c hc; exact absurd rfl hc
    · intro _ _; exact Nat.le_refl _
  have h2 : QLawful self qSelf mid final := by
    refine ⟨?_, ?_⟩
    · intro c hc
      by_cases hcc : c = chap
      · subst hcc; simp [mid]
      · simp [final, mid, hcc] at hc
    · intro c hc; exact absurd rfl hc
  have _ := hlt
  exact ⟨final, .step (.step .refl h1) h2, by simp [final]⟩

/-- Conversely, if `votes < s.quorum self` and `votes < s.quorum chap`, no finite sequence of
lawful steps can ever lower `chap`'s quorum or alter `chap`. -/
theorem self_lock_preserves {C : Type} {self chap : C} {votes : Nat} {s s' : Charter C}
    (hself : votes < s.quorum self) (hchap : votes < s.quorum chap)
    (hr : QReach self votes s s') :
    s'.intact chap = s.intact chap ∧ s'.quorum self = s.quorum self ∧ s'.quorum chap = s.quorum chap := by
  induction hr with
  | refl => exact ⟨rfl, rfl, rfl⟩
  | @step b c _ hl ih =>
    obtain ⟨hi, hqs, hqc⟩ := ih
    have hqs' : c.quorum self = s.quorum self := by
      by_cases h : c.quorum self = b.quorum self
      · rw [h, hqs]
      · have := hl.2 self h; omega
    have hqc' : c.quorum chap = s.quorum chap := by
      by_cases h : c.quorum chap = b.quorum chap
      · rw [h, hqc]
      · have := hl.2 chap h; omega
    have hi' : c.intact chap = s.intact chap := by
      by_cases h : c.intact chap = b.intact chap
      · rw [h, hi]
      · have := hl.1 chap h; omega
    exact ⟨hi', hqs', hqc'⟩

/-! ## Chilean vote-threshold model (`carries`)

In Chile's Congress, constitutional quorums are fractions of *members in office*
(`diputados y senadores en ejercicio`): currently 155 deputies and 50 senators. -/

/-- `ayes` affirmative votes out of `total` members in office carry a `num / den` quorum. -/
def carries (num den total ayes : Nat) : Prop :=
  num * total ≤ den * ayes ∧ ayes ≤ total

instance (num den total ayes : Nat) : Decidable (carries num den total ayes) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Monotonicity of Chile's three historical constitutional quorums: `2/3 → 3/5 → 4/7`. -/
theorem two_thirds_implies_three_fifths {total ayes : Nat} (h : carries 2 3 total ayes) :
    carries 3 5 total ayes := by
  rcases h with ⟨h1, h2⟩
  exact ⟨by omega, h2⟩

theorem three_fifths_implies_four_sevenths {total ayes : Nat} (h : carries 3 5 total ayes) :
    carries 4 7 total ayes := by
  rcases h with ⟨h1, h2⟩
  exact ⟨by omega, h2⟩

/-! ### Cámara de Diputados (155 seats) -/

/-- In the 155-seat Cámara, 4/7 requires exactly 89 votes; 67 deputies form a blocking minority. -/
theorem camara_four_sevenths :
    carries 4 7 155 89 ∧ (∀ a, carries 4 7 155 a → 89 ≤ a) ∧
    (∀ a, carries 4 7 155 a → 155 - a < 67) ∧ carries 4 7 155 (155 - 66) := by
  refine ⟨by decide, ?_, ?_, by decide⟩
  · rintro a ⟨h, _⟩; omega
  · rintro a ⟨h, _⟩; omega

/-- In the 155-seat Cámara, 3/5 requires exactly 93 votes; 63 deputies form a blocking minority. -/
theorem camara_three_fifths :
    carries 3 5 155 93 ∧ (∀ a, carries 3 5 155 a → 93 ≤ a) ∧
    (∀ a, carries 3 5 155 a → 155 - a < 63) ∧ carries 3 5 155 (155 - 62) := by
  refine ⟨by decide, ?_, ?_, by decide⟩
  · rintro a ⟨h, _⟩; omega
  · rintro a ⟨h, _⟩; omega

/-- In the 155-seat Cámara, 2/3 requires exactly 104 votes; 52 deputies form a blocking minority. -/
theorem camara_two_thirds :
    carries 2 3 155 104 ∧ (∀ a, carries 2 3 155 a → 104 ≤ a) ∧
    (∀ a, carries 2 3 155 a → 155 - a < 52) ∧ carries 2 3 155 (155 - 51) := by
  refine ⟨by decide, ?_, ?_, by decide⟩
  · rintro a ⟨h, _⟩; omega
  · rintro a ⟨h, _⟩; omega

/-! ### Senado (50 seats) -/

/-- In the 50-seat Senado, 4/7 requires exactly 29 votes; 22 senators form a blocking minority. -/
theorem senado_four_sevenths :
    carries 4 7 50 29 ∧ (∀ a, carries 4 7 50 a → 29 ≤ a) ∧
    (∀ a, carries 4 7 50 a → 50 - a < 22) ∧ carries 4 7 50 (50 - 21) := by
  refine ⟨by decide, ?_, ?_, by decide⟩
  · rintro a ⟨h, _⟩; omega
  · rintro a ⟨h, _⟩; omega

/-- In the 50-seat Senado, 3/5 requires exactly 30 votes; 21 senators form a blocking minority. -/
theorem senado_three_fifths :
    carries 3 5 50 30 ∧ (∀ a, carries 3 5 50 a → 30 ≤ a) ∧
    (∀ a, carries 3 5 50 a → 50 - a < 21) ∧ carries 3 5 50 (50 - 20) := by
  refine ⟨by decide, ?_, ?_, by decide⟩
  · rintro a ⟨h, _⟩; omega
  · rintro a ⟨h, _⟩; omega

/-- In the 50-seat Senado, 2/3 requires exactly 34 votes; 17 senators form a blocking minority. -/
theorem senado_two_thirds :
    carries 2 3 50 34 ∧ (∀ a, carries 2 3 50 a → 34 ≤ a) ∧
    (∀ a, carries 2 3 50 a → 50 - a < 17) ∧ carries 2 3 50 (50 - 16) := by
  refine ⟨by decide, ?_, ?_, by decide⟩
  · rintro a ⟨h, _⟩; omega
  · rintro a ⟨h, _⟩; omega

/-- After Ley 21.481 (2022), Congress can pass a constitutional amendment with 89 deputies and 29 senators
(`4/7`), yet overriding a presidential veto under Art. 128 still requires 104 deputies and 34 senators (`2/3`)
— an asymmetry of 15 deputies and 5 senators. -/
theorem veto_override_asymmetry_2022 :
    carries 4 7 155 89 ∧ ¬ carries 2 3 155 89 ∧
    carries 4 7 50 29 ∧ ¬ carries 2 3 50 29 ∧
    (104 - 89 = 15) ∧ (34 - 29 = 5) := by
  decide

/-- Instantiation of `two_step_quorum_collapse` for Chile's 1980 Cámara (155 seats):
93 votes (`3/5`) could not directly alter a `2/3` chapter (104 votes), yet sufficed in two lawful steps. -/
theorem chile_1980_quorum_collapse :
    let c1980 : Charter Feature :=
      ⟨fun f => if f = amendingChapter then 93 else 104, fun _ => true⟩
    (∀ s', QLawful amendingChapter 93 c1980 s' → s'.intact basesInstitucionalidad = true) ∧
    (∃ s', QReach amendingChapter 93 c1980 s' ∧ s'.intact basesInstitucionalidad = false) := by
  let c1980 : Charter Feature :=
    ⟨fun f => if f = amendingChapter then 93 else 104, fun _ => true⟩
  have hlt : c1980.quorum amendingChapter < c1980.quorum basesInstitucionalidad := by decide
  refine ⟨fun s' hs' => ?_, two_step_quorum_collapse (self := amendingChapter) (chap := basesInstitucionalidad) (s := c1980) hlt⟩
  exact one_step_blocked (self := amendingChapter) (chap := basesInstitucionalidad) (s := c1980) hlt hs'

end Carta.Amendment
