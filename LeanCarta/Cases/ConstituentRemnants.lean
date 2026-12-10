import LeanCarta.Const
import LeanCarta.Kernel.Search
/-!
# Case Study 4: Thirty-Two Expired Constituent Articles Still Alive in Chapter XV

Chapter XV (`Reforma de la Constitución y del Procedimiento para Elaborar una
Nueva Constitución de la República`) originally contained just **3 articles**
(Arts. 127–129). Two constituent processes appended **32 procedural articles**:

* **Process 1 (2019–2022, Convención Constitucional)**: Arts. 130–143 (14 articles,
  created by Ley 21.200 on `2019-12-24`; proposal rejected on `2022-09-04`).
* **Process 2 (2023, Consejo Constitucional)**: Arts. 144–161 (18 articles,
  created by Ley 21.533 on `2023-01-17`; proposal rejected on `2023-12-17`).

None of the 32 articles has ever been repealed. On `2026-04-16`, all 32 remain in
force verbatim — accounting for **91.4%** of Chapter XV's articles (32 of 35) and
**95.6%** of its UTF-8 bytes (75,019 of 78,478 bytes) — still calling elections and
plebiscites fixed in 2020 and 2023.
-/

namespace Carta.Cases.ConstituentRemnants

/-! ## Verbatim Citations of Expired Constituent Dates -/

/-- Art. 130 still calls the entry plebiscite for 25 October 2020 on 2026-04-16. -/
cite a130_plebiscite_2020 : a130 at 20260416 says "25 de octubre de 2020"

/-- Art. 142 still regulates the constitutional plebiscite for the dissolved Convención. -/
cite a142_convencion : a142 at 20260416 says "Convención"

/-- Art. 144 still calls the election of the Consejo Constitucional for 7 May 2023. -/
cite a144_consejo_2023 : a144 at 20260416 says "7 de mayo de 2023"

/-- Art. 159 still schedules the exit plebiscite for 17 December 2023. -/
cite a159_plebiscite_2023 : a159 at 20260416 says "17 de diciembre de 2023"

/-! ## Partition of Chapter XV -/

/-- The 3 permanent constitutional-amendment articles (Arts. 127–129). -/
def permanentAmendment : List Article :=
  [a127, a128, a129]

/-- Process 1 (2019–2022 Convención Constitucional): 14 articles (Arts. 130–143). -/
def processOne : List Article :=
  [a130, a131, a132, a133, a134, a135, a136, a137, a138, a139, a140, a141, a142, a143]

/-- Process 2 (2023 Consejo Constitucional): 18 articles (Arts. 144–161). -/
def processTwo : List Article :=
  [a144, a145, a146, a147, a148, a149, a150, a151, a152, a153, a154, a155, a156, a157,
   a158, a159, a160, a161]

/-- All 32 expired constituent-process articles still sitting inside Chapter XV. -/
def expiredConstituent : List Article :=
  [a130, a131, a132, a133, a134, a135, a136, a137, a138, a139, a140, a141, a142, a143,
   a144, a145, a146, a147, a148, a149, a150, a151, a152, a153, a154, a155, a156, a157,
   a158, a159, a160, a161]

/-- Chapter XV is the exact concatenation of the 3 permanent articles and the 32 expired ones. -/
theorem chapterXV_decomposition :
    capituloXV = permanentAmendment ++ expiredConstituent ∧
    expiredConstituent = processOne ++ processTwo :=
  ⟨rfl, rfl⟩

/-! ## Kernel-Verified Presence and Dominance Theorems -/

/-- All 32 constituent-process articles (Arts. 130–161) remain active on 2026-04-16. -/
theorem thirty_two_expired_articles :
    expiredConstituent.length = 32 ∧
    expiredConstituent.all (fun a => (a.on edition).isSome) = true := by
  decide +kernel

/-- Expired constituent articles comprise over 91% of Chapter XV (32 of 35 = 91.4%). -/
theorem share_of_chapterXV :
    expiredConstituent.length * 100 / capituloXV.length ≥ 91 := by
  decide +kernel

/-- Exact breakdown of Chapter XV's 35 articles: 3 permanent, 14 from Process 1, 18 from Process 2. -/
theorem exact_article_counts :
    permanentAmendment.length = 3 ∧
    processOne.length = 14 ∧
    processTwo.length = 18 ∧
    expiredConstituent.length = 32 ∧
    capituloXV.length = 35 := by
  decide +kernel

/-- Total UTF-8 bytes of a list of provisions in the live `2026-04-16` edition. -/
def totalBytes (as : List Article) : Nat :=
  (as.map fun a => (a.today.map Text.len).getD 0).foldl (· + ·) 0

/-- By text volume, expired constituent rules account for over 95% of Chapter XV
    (75,019 of 78,478 bytes = 95.6%), dwarfing the 3,459 bytes of permanent amendment rules. -/
theorem byte_share_of_chapterXV :
    totalBytes permanentAmendment = 3459 ∧
    totalBytes expiredConstituent = 75019 ∧
    totalBytes capituloXV = 78478 ∧
    totalBytes expiredConstituent * 100 / totalBytes capituloXV ≥ 95 := by
  decide +kernel

/-- None of the 32 articles existed before Ley 21.200 (2019-12-24), and none has been
    modified or repealed since 2023-11-07. -/
theorem lifecycle_bounds :
    expiredConstituent.all (fun a => (a.on 20191223).isNone) = true ∧
    expiredConstituent.all (fun a => a.settled 20231107) = true := by
  decide +kernel

end Carta.Cases.ConstituentRemnants
