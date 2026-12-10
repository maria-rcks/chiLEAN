import LeanCarta.Model.Days
import LeanCarta.Const.TransitoriasA
import LeanCarta.Const.TransitoriasB
import LeanCarta.Const.Pre2005
/-!
# Transitory Provisions and Sunsets (`1980–2026`)

Chile's Constitution carries three distinct strata of transitory provisions
(`Disposiciones Transitorias`), each formally verified against the kernel history:
1. **Derogated 1980 dictatorship-transition transitories (`pt13`, `pt14`, `pt27`, `pFinal`)**:
   governed the 1981–1989 presidential period of General Augusto Pinochet, the military Junta,
   and the 1988 presidential plebiscite; all stood from `1980-08-11` and were repealed on
   `2005-08-26` (Ley 20.050).
2. **Lingering 1980 transitories (`t1`, `t2`, `t3`)**: never edited once since `1980-08-11`
   and still printed in the live `2026-04-16` edition — including `t2`, still waiting for a
   "new Mining Code" enacted in 1983.
3. **Post-2005 and 2020–2026 transitories (`t12`, `t23`, `t39`, `t50`, `t54`, `t55`, `t56`)**:
   created by later reforms (Lagos's 6-year term, 2009 voluntary vote, 2020–2021 COVID-19
   pension withdrawals, 2025 foreign-suffrage reform, and April 2026 Gendarmería reform)
   and still standing verbatim in the live edition.
-/

namespace Carta.Sunsets

variable {d : Nat}

/-! ## 1. Derogated 1980 dictatorship-transition transitories (`pt13`, `pt14`, `pt27`, `pFinal`) -/

cite pt13_1980_term : pt13 at 19800811 says "durará el tiempo que establece el artículo 25"
cite pt14_1980_pinochet : pt14 at 19800811 says "General de Ejército don Augusto Pinochet Ugarte"
cite pt27_1980_plebiscite : pt27 at 19800811 says "proponer al país, por la unanimidad de ellos, sujeto a la ratificación de la ciudadanía"

/-- `pt13`, `pt14`, and `pt27` stood in 1980 and were `none` on 26 August 2005 (Ley 20.050). -/
theorem dictatorship_transitories_derogated :
    (pt13.on 19800811).isSome = true ∧ pt13.on 20050826 = none ∧
    (pt14.on 19800811).isSome = true ∧ pt14.on 20050826 = none ∧
    (pt27.on 19800811).isSome = true ∧ pt27.on 20050826 = none := by
  decide +kernel

/-- Exact day-range lifespans of `pt13`, `pt14`, `pt27`, and `pFinal`: `[19800811, 20050826)`. -/
theorem pt13_lifespan (h : 19800811 ≤ d) :
    (pt13.on d).isSome = lit [19800811, 20050826] d :=
  Article.follows_sound (P := Option.isSome) (by decide +kernel) h

theorem pt14_lifespan (h : 19800811 ≤ d) :
    (pt14.on d).isSome = lit [19800811, 20050826] d :=
  Article.follows_sound (P := Option.isSome) (by decide +kernel) h

theorem pt27_lifespan (h : 19800811 ≤ d) :
    (pt27.on d).isSome = lit [19800811, 20050826] d :=
  Article.follows_sound (P := Option.isSome) (by decide +kernel) h

theorem pFinal_lifespan (h : 19800811 ≤ d) :
    (pFinal.on d).isSome = lit [19800811, 20050826] d :=
  Article.follows_sound (P := Option.isSome) (by decide +kernel) h

/-- Plain interval form: `pt14` stood in the Constitution for every day from 1980 until 25 August 2005. -/
theorem pt14_window_iff (h : 19800811 ≤ d) :
    (pt14.on d).isSome = true ↔ 19800811 ≤ d ∧ d < 20050826 := by
  rw [pt14_lifespan h, Days.lit_two (by decide)]

/-! ## 2. Lingering 1980 transitories still alive in 2026 (`t1`, `t2`, `t3`) -/

cite t1_still_printed : t1 at 20260416 says "Mientras se dictan las disposiciones que den cumplimiento a lo prescrito en el inciso tercero del número 1º del artículo 19"
cite t2_still_printed : t2 at 20260416 says "Mientras se dicta el nuevo Código de Minería"
cite t3_still_printed : t3 at 20260416 says "La gran minería del cobre"

/-- `t1`, `t2`, and `t3` have zero constitutional edits since 11 August 1980. -/
theorem t1_t2_t3_never_edited :
    t1.edits = [] ∧ t2.edits = [] ∧ t3.edits = [] := ⟨rfl, rfl, rfl⟩

/-- `t1`, `t2`, and `t3` existed in 1980 and are still `isSome` on 16 April 2026. -/
theorem t1_t2_t3_still_alive :
    (t1.on 19800811).isSome = true ∧ (t1.on 20260416).isSome = true ∧
    (t2.on 19800811).isSome = true ∧ (t2.on 20260416).isSome = true ∧
    (t3.on 19800811).isSome = true ∧ (t3.on 20260416).isSome = true := by
  decide +kernel

/-- Universal persistence: `t1`, `t2`, and `t3` have stood on every single day since 1980. -/
theorem t1_always_alive (h : 19800811 ≤ d) : (t1.on d).isSome = true := by
  have h1 : (t1.on d).isSome = lit [19800811] d :=
    Article.follows_sound (P := Option.isSome) (by decide +kernel) h
  rw [h1]; exact Days.lit_one.mpr h

theorem t2_always_alive (h : 19800811 ≤ d) : (t2.on d).isSome = true := by
  have h1 : (t2.on d).isSome = lit [19800811] d :=
    Article.follows_sound (P := Option.isSome) (by decide +kernel) h
  rw [h1]; exact Days.lit_one.mpr h

theorem t3_always_alive (h : 19800811 ≤ d) : (t3.on d).isSome = true := by
  have h1 : (t3.on d).isSome = lit [19800811] d :=
    Article.follows_sound (P := Option.isSome) (by decide +kernel) h
  rw [h1]; exact Days.lit_one.mpr h

/-! ## 3. Post-2005 and 2020–2026 transitories (`t12`, `t23`, `t39`, `t50`, `t54`, `t55`, `t56`) -/

cite t12_lagos_six_years : t12 at 20260416 says "será de seis años"
cite t23_voluntary_vote : t23 at 20260416 says "voluntariedad del voto"
cite t39_first_withdrawal : t39 at 20260416 says "retirar hasta el 10 por ciento"
cite t50_third_withdrawal : t50 at 20260416 says "un nuevo retiro de hasta el 10 por ciento"
cite t54_foreign_vote_2026 : t54 at 20260416 says "comenzarán a regir desde el año 2026"
cite t55_gendarmeria_twelve_months : t55 at 20260416 says "Dentro del plazo de doce meses"
cite t56_gendarmeria_dissolved : t56 at 20260416 says "asociaciones de funcionarios de Gendarmería de Chile quedarán disueltas"

/-- `t12` entered on 26 August 2005 (Ley 20.050) and remains in force. -/
theorem t12_lifespan (h : 19800811 ≤ d) :
    (t12.on d).isSome = lit [20050826] d :=
  Article.follows_sound (P := Option.isSome) (by decide +kernel) h

/-- `t23` entered on 4 April 2009 (Ley 20.337) and remains in force. -/
theorem t23_lifespan (h : 19800811 ≤ d) :
    (t23.on d).isSome = lit [20090404] d :=
  Article.follows_sound (P := Option.isSome) (by decide +kernel) h

/-- `t39` (first COVID-19 10% pension withdrawal) entered on 30 July 2020 (Ley 21.248) and remains in force. -/
theorem t39_lifespan (h : 19800811 ≤ d) :
    (t39.on d).isSome = lit [20200730] d :=
  Article.follows_sound (P := Option.isSome) (by decide +kernel) h

/-- `t50` (third COVID-19 10% pension withdrawal) entered on 28 April 2021 (Ley 21.330) and remains in force. -/
theorem t50_lifespan (h : 19800811 ≤ d) :
    (t50.on d).isSome = lit [20210428] d :=
  Article.follows_sound (P := Option.isSome) (by decide +kernel) h

/-- `t54` (foreign-voter suffrage transition) entered on 7 October 2025 (Ley 21.773) and remains in force. -/
theorem t54_lifespan (h : 19800811 ≤ d) :
    (t54.on d).isSome = lit [20251007] d :=
  Article.follows_sound (P := Option.isSome) (by decide +kernel) h

/-- `t55` (Gendarmería 12-month reinserción bill) entered on 16 April 2026 (Ley 21.810). -/
theorem t55_lifespan (h : 19800811 ≤ d) :
    (t55.on d).isSome = lit [20260416] d :=
  Article.follows_sound (P := Option.isSome) (by decide +kernel) h

/-- `t56` (Gendarmería staff associations dissolution) entered on 16 April 2026 (Ley 21.810). -/
theorem t56_lifespan (h : 19800811 ≤ d) :
    (t56.on d).isSome = lit [20260416] d :=
  Article.follows_sound (P := Option.isSome) (by decide +kernel) h

/-- All seven post-2005/2020–2026 transitories were absent in 1980 and stand live on 16 April 2026. -/
theorem post2005_transitories_absent_1980_live_2026 :
    [t12, t23, t39, t50, t54, t55, t56].all
      (fun a => (a.on 19800811).isNone && (a.on 20260416).isSome) = true := by
  decide +kernel

/-- The live 2026 Constitution carries 56 numbered transitory provisions (`t1`–`t56`). -/
theorem active_transitories_count :
    transitoriasA.length + transitoriasB.length = 56 := rfl

end Carta.Sunsets
