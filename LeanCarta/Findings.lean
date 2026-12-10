import LeanCarta.Const
import LeanCarta.Kernel.Search
/-!
# Kernel-Verified Findings in the Live Chilean Constitution (2026-04-16)

Every quotation and textual anomaly below is proved verbatim against the official
BCN LeyChile edition (`2026-04-16`) via `cite` and `decide +kernel`.
-/

namespace Carta.Findings

/-- Art. 25 sets the presidential term at four years. -/
cite president_four_years : a25 at 20260416 says "cuatro años"
/-- Yet Disposición Transitoria 12ª (written for Ricardo Lagos in 2005 with no date or name) still reads six years verbatim. -/
cite t12_six_years : t12 at 20260416 says "El mandato del Presidente de la República en ejercicio será de seis años"
/-- Literal contradiction between Art. 25 (4 years) and active undated T12 (6 years). -/
theorem term_four_vs_six : a25.speaks 20260416 law!"cuatro años" = true ∧ t12.speaks 20260416 law!"será de seis años" = true ∧ (4 : Nat) ≠ 6 := by
  decide +kernel

/-- Art. 15 restored compulsory voting via Ley 21.524 (2023-01-04). -/
cite art15_compulsory : a15 at 20260416 says "El sufragio será obligatorio en todas las elecciones y plebiscitos"
/-- Yet Disposición Transitoria 23ª (from 2009) still governs voluntary voting in the live Constitution. -/
cite t23_voluntary : t23 at 20260416 says "voluntariedad del voto"
theorem compulsory_vs_voluntary_t23 : a15.speaks 20260416 law!"sufragio será obligatorio" = true ∧ t23.speaks 20260416 law!"voluntariedad del voto" = true := by
  decide +kernel

/-- Official BCN print typo in Disposición Transitoria 31ª: 'equilibro' instead of 'equilibrio'. -/
cite typo_equilibro_t31 : t31 at 20260416 says "Del equilibro entre mujeres y hombres"
theorem equilibro_not_equilibrio_heading : t31.speaks 20260416 law!"Del equilibrio entre mujeres y hombres" = false := by
  decide +kernel

/-- Official BCN print spacing error in Disposición Transitoria 34ª. -/
cite typo_comma_t34 : t34 at 20260416 says "ley Nº 18.695,orgánica"

/-- Disposición Transitoria 2ª still waits for 'el nuevo Código de Minería' — enacted in 1983 (Ley 18.248). -/
cite t2_mining_code_1983 : t2 at 20260416 says "Mientras se dicta el nuevo Código de Minería"

/-- Disposición Transitoria 17ª still places Carabineros and PDI under Defense 'hasta que se dicte la nueva ley' (enacted 2011 & 2025). -/
cite t17_defense_police : t17 at 20260416 says "dependientes del Ministerio encargado de la Defensa Nacional"

/-- Abolished office of 'intendente' (replaced July 2021) still appears in active Art. 132 and T11, T28, T38. -/
cite fossil_intendente_a132 : a132 at 20260416 says "intendentes"
cite fossil_intendente_t11 : t11 at 20260416 says "intendente"
theorem intendente_in_four_active_provisions : ([a132, t11, t28, t38].all (fun a => a.speaks 20260416 law!"intendente")) = true := by
  decide +kernel

/-- The death penalty ('pena de muerte') still stands in Arts. 9 and 19 N° 1 despite ordinary-law abolition in 2001. -/
cite death_penalty_a19 : a19 at 20260416 says "La pena de muerte"
cite death_penalty_a9 : a9 at 20260416 says "pena de muerte"

/-- Chile became the first country in the world to constitutionalize neurorights (Ley 21.383, 2021-10-25). -/
cite neurorights_a19 : a19 at 20260416 says "El desarrollo científico y tecnológico estará al servicio de las personas"
theorem neurorights_absent_before_2021 : a19.speaks 20211024 law!"El desarrollo científico y tecnológico estará al servicio de las personas" = false := by
  decide +kernel

end Carta.Findings
