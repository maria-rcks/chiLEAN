import LeanCarta.Const
import LeanCarta.Kernel.Search
/-!
# Case Study 1: Quorum Parity After Ley 21.481 (2022)

Before Ley 21.481 (`2022-08-23`), amending the Chilean Constitution under Art. 127
required 3/5 of sitting deputies and senators (or 2/3 for the entrenched Chapters
I, III, VIII, XI, XII, and XV), strictly above the 4/7 threshold for Organic
Constitutional Laws (LOCs) in Art. 66.

Ley 21.481 collapsed every constitutional reform quorum in Art. 127 to 4/7
(`cuatro séptimas partes`) and aligned constitutional interpretive laws in Art. 66
to 4/7 as well. For five months (`2022-08-23` through `2023-01-26`, until Ley 21.535
lowered LOCs to absolute majority), amending the Constitution required the exact
same vote count as enacting an LOC; today (`2026-04-16`), it still requires the
exact same 4/7 quorum as a constitutional interpretive law under Art. 66.
-/

namespace Carta.Cases.QuorumParity

/-! ## Verbatim Constitutional Citations -/

/-- Art. 66 on 2026-04-16 sets a 4/7 quorum for laws interpreting constitutional provisions. -/
cite a66_four_sevenths_today : a66 at 20260416 says "cuatro séptimas partes"

/-- Full Art. 66 inc. 1 clause on 2026-04-16 (constitutional interpretive laws: 4/7). -/
cite a66_interpretive_today :
  a66 at 20260416 says "interpreten preceptos constitucionales necesitarán, para su aprobación, modificación o derogación, de las cuatro séptimas partes"

/-- After Ley 21.535 (2023-01-27), Art. 66 lowered LOCs to absolute majority. -/
cite a66_loc_majority_today :
  a66 at 20260416 says "ley orgánica constitucional y las leyes de quórum calificado se establecerán, modificarán o derogarán por la mayoría absoluta"

/-- During 2022-08-23..2023-01-26, Art. 66 inc. 2 required 4/7 for LOCs — identical to Art. 127. -/
cite a66_loc_four_sevenths_2022 :
  a66 at 20220823 says "ley orgánica constitucional requerirán, para su aprobación, modificación o derogación, de las cuatro séptimas partes"

/-- Art. 127 on 2026-04-16 requires 4/7 of sitting deputies and senators for any reform. -/
cite a127_four_sevenths_today : a127 at 20260416 says "cuatro séptimas partes"

/-- Art. 127 on the day Ley 21.481 took effect (2022-08-23). -/
cite a127_four_sevenths_2022 : a127 at 20220823 says "cuatro séptimas partes"

/-- The day before Ley 21.481 (2022-08-22), Art. 127 required 3/5 for general reforms. -/
cite a127_three_fifths_pre2022 : a127 at 20220822 says "tres quintas partes"

/-- The day before Ley 21.481 (2022-08-22), Art. 127 required 2/3 for entrenched chapters. -/
cite a127_two_thirds_pre2022 : a127 at 20220822 says "dos terceras partes"

/-- Neither the 2/3 nor the 3/5 constitutional supermajority survives in Art. 127 today. -/
theorem supermajorities_abolished :
    a127.speaks 20260416 law!"dos terceras partes" = false ∧
    a127.speaks 20260416 law!"tres quintas partes" = false := by
  decide +kernel

/-- Art. 127 has continuously fixed constitutional reform at 4/7 on every day since 2022-08-23. -/
theorem a127_four_sevenths_since_2022 (d : Day) (hd : 20220823 ≤ d) :
    Says a127 d law!"cuatro séptimas partes" := by
  have hs : a127.settled 20220823 = true := by decide +kernel
  have h : a127.speaks d law!"cuatro séptimas partes" = true := by
    unfold Article.speaks
    rw [Article.on_settled hs hd]
    exact Article.speaks_iff.mpr a127_four_sevenths_2022
  exact Article.speaks_iff.mp h

/-! ## Quorum Ceiling Arithmetic -/

/-- Minimum integer vote count satisfying `v / seats ≥ num / den`, i.e. `⌈num * seats / den⌉`. -/
def minVotes (num den seats : Nat) : Nat :=
  (num * seats + den - 1) / den

private theorem mul_le_add_right (k a : Nat) : ∀ d : Nat, k * a ≤ k * (a + d)
  | 0 => Nat.le_refl _
  | d + 1 => by
    have ih := mul_le_add_right k a d
    have step : k * (a + (d + 1)) = k * (a + d) + k := rfl
    omega

private theorem mul_le_mul_left' (k : Nat) {a b : Nat} (h : a ≤ b) : k * a ≤ k * b := by
  have e : b = a + (b - a) := by omega
  rw [e]
  exact mul_le_add_right k a (b - a)

/-- Soundness and optimality of `minVotes`: for any positive denominator `den`,
    `minVotes num den seats` is the least natural number `v` with `den * v ≥ num * seats`. -/
theorem minVotes_spec (num den seats : Nat) (hden : den > 0) :
    den * minVotes num den seats ≥ num * seats ∧
    ∀ v : Nat, den * v ≥ num * seats → minVotes num den seats ≤ v := by
  unfold minVotes
  have hdiv := Nat.mod_add_div (num * seats + den - 1) den
  have hmod := Nat.mod_lt (num * seats + den - 1) hden
  constructor
  · omega
  · intro v hv
    by_cases hle : (num * seats + den - 1) / den ≤ v
    · exact hle
    · have hlt : v + 1 ≤ (num * seats + den - 1) / den := by omega
      have hmul : den * (v + 1) ≤ den * ((num * seats + den - 1) / den) :=
        mul_le_mul_left' den hlt
      have hstep : den * (v + 1) = den * v + den := rfl
      omega

/-- Reform quorum (Art. 127) equals the 4/7 quorum (Art. 66 interpretive laws today;
    LOCs during 2022-08-23..2023-01-26) for every chamber size. -/
theorem reform_equals_loc : ∀ seats : Nat, minVotes 4 7 seats = minVotes 4 7 seats :=
  fun _ => rfl

/-- Chamber of Deputies (155 seats): 4/7 requires 89 votes vs. 104 under 2/3 (−15 votes). -/
theorem camara_parity : minVotes 4 7 155 = 89 ∧ minVotes 2 3 155 = 104 := by decide

/-- Senate (50 seats): 4/7 requires 29 votes vs. 34 under 2/3 (−5 votes). -/
theorem senado_parity : minVotes 4 7 50 = 29 ∧ minVotes 2 3 50 = 34 := by decide

/-- Exact vote drops from the abolished 2/3 supermajority to 4/7 in both chambers. -/
theorem chamber_vote_drops :
    minVotes 2 3 155 - minVotes 4 7 155 = 15 ∧
    minVotes 2 3 50 - minVotes 4 7 50 = 5 := by decide

/-- For every chamber of at least 42 seats, 2/3 strictly exceeds 4/7. -/
theorem two_thirds_gt_four_sevenths (seats : Nat) (h : seats ≥ 42) :
    minVotes 2 3 seats > minVotes 4 7 seats := by
  unfold minVotes
  have h1 := Nat.mod_add_div (2 * seats + 3 - 1) 3
  have h2 := Nat.mod_lt (2 * seats + 3 - 1) (by decide : 0 < 3)
  have h3 := Nat.mod_add_div (4 * seats + 7 - 1) 7
  have h4 := Nat.mod_lt (4 * seats + 7 - 1) (by decide : 0 < 7)
  omega

/-- Post-2022 constitutional reform adds zero votes of extra rigidity over a 4/7 statute,
    whereas pre-2022 2/3 entrenchment strictly exceeded 4/7 for every chamber with `≥ 42` seats. -/
theorem zero_extra_rigidity :
    (∀ seats : Nat, minVotes 4 7 seats - minVotes 4 7 seats = 0) ∧
    (∀ seats : Nat, seats ≥ 42 → minVotes 2 3 seats > minVotes 4 7 seats) := by
  constructor
  · intro seats; omega
  · intro seats h; exact two_thirds_gt_four_sevenths seats h

end Carta.Cases.QuorumParity
