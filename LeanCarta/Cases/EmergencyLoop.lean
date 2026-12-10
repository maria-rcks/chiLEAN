import LeanCarta.Const
import LeanCarta.Kernel.Search
/-!
# Case Study 3: Unbounded State of Emergency Renewal Loop (Art. 42)

Under Art. 42, a constitutional state of emergency (`estado de emergencia`) initially
lasts up to 15 days and may be extended once by the President for another 15 days.
Successive renewals require congressional approval (`acuerdo del Congreso Nacional`),
with **no constitutional upper bound** on total duration or number of renewals.

Before Ley 21.654 (`2024-01-19`), every congressional renewal lasted 15 days.
Ley 21.654 added incisos 4–7 allowing renewals of **30 days** (`períodos de treinta días`)
starting from the sixth successive renewal (`a contar de la sexta prórroga sucesiva`),
cutting the annual congressional voting frequency in half during prolonged emergencies
while preserving the complete absence of a constitutional duration ceiling.
-/

namespace Carta.Cases.EmergencyLoop

/-! ## Verbatim Constitutional Citations -/

/-- The day before Ley 21.654 (2024-01-18), Art. 42 capped the initial term and presidential extension at 15 days. -/
cite a42_fifteen_days_pre2024 :
  a42 at 20240118 says "no podrá extenderse por más de quince días, sin perjuicio de que el Presidente de la República pueda prorrogarlo por igual período"

/-- Pre-Ley 21.654 Art. 42 required congressional agreement for all successive extensions. -/
cite a42_congress_approval_pre2024 :
  a42 at 20240118 says "para sucesivas prórrogas, el Presidente requerirá siempre del acuerdo del Congreso Nacional"

/-- Before Ley 21.654 (2024-01-18), Art. 42 did not mention 30-day renewal periods. -/
theorem a42_no_thirty_days_pre2024 :
    a42.speaks 20240118 law!"treinta días" = false := by
  decide +kernel

/-- On 2024-01-19, Ley 21.654 introduced 30-day renewal periods in Art. 42. -/
cite a42_thirty_days_2024 : a42 at 20240119 says "treinta días"

/-- Exact Ley 21.654 trigger clause on 2024-01-19 (from the 6th successive extension onward). -/
cite a42_sixth_extension_2024 :
  a42 at 20240119 says "a contar de la sexta prórroga sucesiva, el Presidente de la República podrá prorrogarlo por períodos de treinta días"

/-- On 2026-04-16, the 30-day renewal clause remains in force verbatim. -/
cite a42_thirty_days_2026 : a42 at 20260416 says "treinta días"

/-- On 2026-04-16, Congress may also revoke a 30-day extension by absolute majority. -/
cite a42_revocation_2026 :
  a42 at 20260416 says "podrá, por la mayoría absoluta de los senadores y diputados en ejercicio, revocar el acuerdo"

/-- Art. 42 has preserved 30-day renewals on every day since 2024-01-19. -/
theorem a42_thirty_days_since_2024 (d : Day) (hd : 20240119 ≤ d) :
    Says a42 d law!"treinta días" := by
  have hs : a42.settled 20240119 = true := by decide +kernel
  have h : a42.speaks d law!"treinta días" = true := by
    unfold Article.speaks
    rw [Article.on_settled hs hd]
    exact Article.speaks_iff.mpr a42_thirty_days_2024
  exact Article.speaks_iff.mp h

/-! ## Duration and Renewal-Frequency Model -/

/-- Cumulative emergency duration under the 15-day renewal rule:
    initial 15-day declaration plus `k` extensions of 15 days each. -/
def oldDuration (k : Nat) : Nat :=
  15 + 15 * k

/-- Cumulative emergency duration under the 30-day renewal regime:
    initial 15-day declaration + 15-day presidential extension + `k` congressional
    30-day extensions. -/
def newDuration (k : Nat) : Nat :=
  15 + 15 + 30 * k

/-- Exact piecewise Art. 42 duration from a fresh declaration under Ley 21.654:
    initial 15 days + 15-day presidential extension (1st prórroga), followed by
    4 congressional 15-day extensions (prórrogas #2–#5), and 30-day congressional
    extensions starting from the 6th successive prórroga (`k ≥ 5`). -/
def statutoryDuration (k : Nat) : Nat :=
  if k ≤ 4 then 30 + 15 * k else 90 + 30 * (k - 4)

/-- No constitutional ceiling exists: for every finite horizon of days, some number `k`
    of congressional renewals under the 30-day rule meets or exceeds it. -/
theorem unbounded_duration : ∀ horizon : Nat, ∃ k : Nat, newDuration k ≥ horizon := by
  intro horizon
  exact ⟨horizon, by unfold newDuration; omega⟩

/-- The pre-2024 15-day rule and the exact piecewise Ley 21.654 rule are equally unbounded. -/
theorem all_regimes_unbounded :
    (∀ horizon : Nat, ∃ k : Nat, oldDuration k ≥ horizon) ∧
    (∀ horizon : Nat, ∃ k : Nat, statutoryDuration k ≥ horizon) := by
  constructor
  · intro horizon
    exact ⟨horizon, by unfold oldDuration; omega⟩
  · intro horizon
    exact ⟨horizon + 4, by unfold statutoryDuration; split <;> omega⟩

/-- Covering a 365-day year takes 24 extensions under the 15-day rule (23 gives 360 < 365;
    24 gives 375 ≥ 365) vs. 12 extensions under the 30-day rule (11 gives 360 < 365;
    12 gives 390 ≥ 365) — cutting annual votes exactly in half. -/
theorem exact_year_votes_halved :
    oldDuration 23 < 365 ∧ oldDuration 24 ≥ 365 ∧
    newDuration 11 < 365 ∧ newDuration 12 ≥ 365 ∧
    24 = 2 * 12 := by
  decide

/-- Steady-state halving identity: `m` extensions of 30 days cover the exact same days as
    `2 * m + 1` extensions of 15 days, and in the piecewise statutory rule any ongoing
    emergency past the 6th renewal (`k ≥ 4`) adds 360 days every 12 votes instead of 24. -/
theorem steady_state_halving :
    (∀ m : Nat, newDuration m = oldDuration (2 * m + 1)) ∧
    (∀ k : Nat, k ≥ 4 → statutoryDuration (k + 12) = statutoryDuration k + 360) := by
  constructor
  · intro m; unfold newDuration oldDuration; omega
  · intro k hk; unfold statutoryDuration; split <;> split <;> omega

/-- Cumulative emergency duration is monotone (and strictly increasing) in the number of renewals. -/
theorem monotone_duration :
    (∀ k₁ k₂ : Nat, k₁ ≤ k₂ → oldDuration k₁ ≤ oldDuration k₂) ∧
    (∀ k₁ k₂ : Nat, k₁ ≤ k₂ → newDuration k₁ ≤ newDuration k₂) ∧
    (∀ k₁ k₂ : Nat, k₁ < k₂ → newDuration k₁ < newDuration k₂) ∧
    (∀ k₁ k₂ : Nat, k₁ < k₂ → statutoryDuration k₁ < statutoryDuration k₂) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k₁ k₂ h; unfold oldDuration; omega
  · intro k₁ k₂ h; unfold newDuration; omega
  · intro k₁ k₂ h; unfold newDuration; omega
  · intro k₁ k₂ h; unfold statutoryDuration; split <;> split <;> omega

end Carta.Cases.EmergencyLoop
