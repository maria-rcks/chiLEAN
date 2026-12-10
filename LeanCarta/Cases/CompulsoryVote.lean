import LeanCarta.Const
import LeanCarta.Kernel.Search
/-!
# Case Study 2: Compulsory Voting Flip-Flop and the Orphaned T23 Contradiction

Article 15 has traversed three distinct suffrage regimes since 1980:
1. **Compulsory** (`1980-08-11` – `2009-04-03`, original 1980 Constitution & Decreto 100);
2. **Voluntary** (`2009-04-04` – `2023-01-03`, enacted by Ley 20.337);
3. **Compulsory again** (`2023-01-04` – present, restored by Ley 21.524 and refined by
   Ley 21.773 on `2026-01-01`).

When Ley 21.524 restored compulsory voting in Art. 15, it never repealed Disposición
Transitoria 23ª (inserted by Ley 20.337 in 2009). As a result, the live `2026-04-16`
Constitution simultaneously mandates compulsory voting in Art. 15 and retains an active
transitory clause governing `"voluntariedad del voto"` in Art. 15.
-/

namespace Carta.Cases.CompulsoryVote

/-! ## Verbatim Historical Citations -/

/-- Original 1980 Art. 15 established compulsory voting for citizens. -/
cite a15_compulsory_1980 : a15 at 19800811 says "obligatorio"

/-- Ley 20.337 (2009-04-04) amended Art. 15 to make suffrage voluntary. -/
cite a15_voluntary_2009 :
  a15 at 20090404 says "el sufragio será personal, igualitario, secreto y voluntario"

/-- Art. 15 remained voluntary in 2012 (after Ley 20.568 brought automatic registration into force). -/
cite a15_voluntary_2012 :
  a15 at 20120306 says "el sufragio será personal, igualitario, secreto y voluntario"

/-- Ley 21.524 (2023-01-04) restored compulsory voting in Art. 15. -/
cite a15_compulsory_2023 :
  a15 at 20230104 says "El sufragio será obligatorio para los electores en todas las elecciones y plebiscitos"

/-- On 2026-04-16 (after Ley 21.773), Art. 15 mandates compulsory voting across all elections and plebiscites. -/
cite a15_compulsory_2026 :
  a15 at 20260416 says "El sufragio será obligatorio en todas las elecciones y plebiscitos"

/-- Verbatim `"obligatorio"` witness in Art. 15 on 2026-04-16. -/
cite a15_compulsory_2026_word : a15 at 20260416 says "obligatorio"

/-- Disposición Transitoria 23ª (inserted 2009-04-04) governs voluntary voting. -/
cite t23_voluntary_2009 : t23 at 20090404 says "voluntariedad del voto"

/-- Yet T23 remains in force verbatim on 2026-04-16, still referencing voluntary voting. -/
cite t23_voluntary_2026 : t23 at 20260416 says "voluntariedad del voto"

/-- T23 explicitly targets Art. 15 (and Art. 18) on 2026-04-16. -/
cite t23_targets_a15_2026 : t23 at 20260416 says "artículos 15 y 18"

/-! ## Regime Predicates and Temporal Proofs -/

/-- Does Art. 15 mandate compulsory suffrage on day `d`? -/
def isCompulsory (d : Day) : Bool :=
  a15.speaks d law!"obligatorio"

/-- Does Art. 15 establish voluntary suffrage on day `d`? -/
def isVoluntary (d : Day) : Bool :=
  a15.speaks d law!"voluntario"

/-- The three suffrage regimes of Art. 15 across 1980, 2015, and 2026:
    compulsory (true), voluntary (false), and compulsory again (true). -/
theorem three_regimes :
    isCompulsory 19800811 = true ∧ isVoluntary 19800811 = false ∧
    isCompulsory 20150101 = false ∧ isVoluntary 20150101 = true ∧
    isCompulsory 20260416 = true ∧ isVoluntary 20260416 = false := by
  decide +kernel

/-- Every single day from 1980-08-11 through 2009-04-03 had compulsory voting under Art. 15. -/
theorem compulsory_era_one (d : Nat) (h1 : 19800811 ≤ d) (h2 : d ≤ 20090403) :
    isCompulsory d = true ∧ isVoluntary d = false := by
  unfold isCompulsory isVoluntary Article.speaks
  by_cases h : d ≤ 20050921
  · have hq : a15.quiet 19800811 20050921 = true := by decide +kernel
    rw [Article.on_const hq h1 h]
    decide +kernel
  · have h1' : 20050922 ≤ d := by omega
    have hq : a15.quiet 20050922 20090403 = true := by decide +kernel
    rw [Article.on_const hq h1' h2]
    decide +kernel

/-- Every single day from 2009-04-04 through 2023-01-03 had voluntary voting under Art. 15. -/
theorem voluntary_era (d : Day) (h1 : 20090404 ≤ d) (h2 : d ≤ 20230103) :
    isCompulsory d = false ∧ isVoluntary d = true := by
  have hq : a15.quiet 20090404 20230103 = true := by decide +kernel
  unfold isCompulsory isVoluntary Article.speaks
  rw [Article.on_const hq h1 h2]
  decide +kernel

/-- Every single day from 2023-01-04 onward has compulsory voting under Art. 15. -/
theorem compulsory_era_two (d : Day) (hd : 20230104 ≤ d) :
    isCompulsory d = true :=
  Article.always_sound (a := a15) (s := 20230104)
    (P := fun t => hears t law!"obligatorio")
    (by decide +kernel) hd

/-! ## Live Textual Contradiction (Art. 15 vs. T23) -/

/-- On 2026-04-16, Art. 15 mandates compulsory voting while active Disposición Transitoria 23ª
    still purports to govern `"voluntariedad del voto"` in `"artículos 15 y 18"`. -/
theorem t23_contradicts_a15 :
    isCompulsory edition = true ∧
    t23.speaks edition law!"voluntariedad del voto" = true ∧
    t23.speaks edition law!"artículos 15 y 18" = true :=
  ⟨Article.speaks_iff.mpr a15_compulsory_2026_word,
   Article.speaks_iff.mpr t23_voluntary_2026,
   Article.speaks_iff.mpr t23_targets_a15_2026⟩

/-- The Art. 15 / T23 contradiction has held on every single day since 2023-01-04. -/
theorem contradiction_persists_since_2023 (d : Nat) (hd : 20230104 ≤ d) :
    isCompulsory d = true ∧ t23.speaks d law!"voluntariedad del voto" = true := by
  refine ⟨compulsory_era_two d hd, ?_⟩
  have hs : t23.settled 20090404 = true := by decide +kernel
  have hd' : 20090404 ≤ d := by omega
  unfold Article.speaks
  rw [Article.on_settled hs hd']
  exact Article.speaks_iff.mpr t23_voluntary_2009

end Carta.Cases.CompulsoryVote
