import LeanCarta.Kernel.Search
import LeanCarta.Const.CapituloIII
import LeanCarta.Const.CapituloIV
/-!
# States of Constitutional Exception (`Arts. 39–45`)

Chile's Constitution establishes a closed catalog of four states of constitutional
exception (`asamblea`, `sitio`, `catástrofe`, `emergencia`), strictly dividing:
- **Declaring authority**: `asamblea` and `sitio` require prior agreement of Congress;
  `catástrofe` and `emergencia` are declared unilaterally by the President.
- **Tacit approval clock**: when Congress must decide (Art. 40, incorporated by Arts. 41
  and 42), it has 5 days to accept or reject without amendments; silence after 5 days
  counts as approval.
- **Duration & renewal caps**: `sitio` (15 days), `emergencia` (15 days + one unilateral
  15-day renewal; Congress required thereafter; 30-day renewals starting on the 6th
  successive renewal since Ley 21.654 of 2024), `catástrofe` (Congress may revoke after
  180 days and must approve periods over 1 year), `asamblea` (duration of external war).
- **Suspendable vs. restrictable rights**: only `asamblea` and `sitio` can *suspend* any
  right; `catástrofe` and `emergencia` can only *restrict* enumerated rights; and core
  non-derogable rights (`vida`, `integridad`, `debidoProceso`) are never affected in any state.
- **Judicial review**: unlike 1980's Art. 41 N° 3 (which barred habeas corpus and recurso de
  protección), Art. 45 since 2005 always preserves judicial recourse against particular measures.
-/

namespace Carta.Exception

/-! ## Verbatim textual anchors (`a39`–`a45`, `a19`) -/

cite closed_catalog : a39 at 20260416 says "guerra externa o interna, conmoción interior, emergencia y calamidad pública, cuando afecten gravemente el normal desenvolvimiento de las instituciones del Estado."

cite asamblea_sitio_authority : a40 at 20260416 says "El estado de asamblea, en caso de guerra exterior, y el estado de sitio, en caso de guerra interna o grave conmoción interior, lo declarará el Presidente de la República, con acuerdo del Congreso Nacional."
cite congress_five_days : a40 at 20260416 says "dentro del plazo de cinco días"
cite congress_tacit_approval : a40 at 20260416 says "sin que pueda introducirle modificaciones. Si el Congreso no se pronunciara dentro de dicho plazo, se entenderá que aprueba la proposición del Presidente."
cite sitio_fifteen_days : a40 at 20260416 says "La declaración de estado de sitio sólo podrá hacerse por un plazo de quince días"
cite sitio_provisional_only_reunion : a40 at 20260416 says "en este último estado sólo podrá restringir el ejercicio del derecho de reunión"

cite catastrofe_authority : a41 at 20260416 says "El estado de catástrofe, en caso de calamidad pública, lo declarará el Presidente de la República"
cite catastrofe_180_days_revoke : a41 at 20260416 says "El Congreso Nacional podrá dejar sin efecto la declaración transcurridos ciento ochenta días"
cite catastrofe_one_year_congress : a41 at 20260416 says "sólo podrá declarar el estado de catástrofe por un período superior a un año con acuerdo del Congreso Nacional."

cite emergencia_fifteen_plus_fifteen : a42 at 20260416 says "El estado de emergencia no podrá extenderse por más de quince días, sin perjuicio de que el Presidente de la República pueda prorrogarlo por igual período. Sin embargo, para sucesivas prórrogas, el Presidente requerirá siempre del acuerdo del Congreso Nacional."
cite emergencia_sixth_renewal_thirty : a42 at 20260416 says "a contar de la sexta prórroga sucesiva, el Presidente de la República podrá prorrogarlo por períodos de treinta días"
cite emergencia_congress_revocation : a42 at 20260416 says "el Congreso Nacional podrá, por la mayoría absoluta de los senadores y diputados en ejercicio, revocar el acuerdo."

cite asamblea_powers : a43 at 20260416 says "suspender o restringir la libertad personal, el derecho de reunión y la libertad de trabajo."
cite sitio_locomocion : a43 at 20260416 says "restringir la libertad de locomoción y arrestar a las personas en sus propias moradas"
cite sitio_reunion : a43 at 20260416 says "Podrá, además, suspender o restringir el ejercicio del derecho de reunión."
cite catastrofe_powers : a43 at 20260416 says "Por la declaración del estado de catástrofe, el Presidente de la República podrá restringir las libertades de locomoción y de reunión."
cite emergencia_powers : a43 at 20260416 says "Por la declaración del estado de emergencia, el Presidente de la República podrá restringir las libertades de locomoción y de reunión."

cite measures_no_prolongation : a44 at 20260416 says "Las medidas que se adopten durante los estados de excepción no podrán, bajo ninguna circunstancia, prolongarse más allá de la vigencia de los mismos."

cite courts_no_factual_predicate : a45 at 20260416 says "Los tribunales de justicia no podrán calificar los fundamentos ni las circunstancias de hecho invocados por la autoridad para decretar los estados de excepción, sin perjuicio de lo dispuesto en el artículo 39."
cite courts_always_particular_measures : a45 at 20260416 says "No obstante, respecto de las medidas particulares que afecten derechos constitucionales, siempre existirá la garantía de recurrir ante las autoridades judiciales a través de los recursos que corresponda."

cite amparo_barred_1980 : a45 at 19800811 says "Los recursos a que se refiere el artículo 21 no seran procedentes en los estados de asamblea y de sitio"
cite proteccion_barred_1980 : a45 at 19800811 says "El recurso de protección no procedera en los estados de excepción"

cite right_to_life_and_integrity : a19 at 20260416 says "El derecho a la vida y a la integridad física y psíquica de la persona."
cite due_process_guarantee : a19 at 20260416 says "Toda sentencia de un órgano que ejerza jurisdicción debe fundarse en un proceso previo legalmente tramitado."

/-! ## The four states and declaring authority -/

inductive State where
  | asamblea
  | sitio
  | catastrofe
  | emergencia
  deriving DecidableEq, Repr

inductive Authority where
  | presidentWithCongress
  | presidentAlone
  deriving DecidableEq, Repr

/-- Declaring authority required to initiate each state (Arts. 40–42). -/
def declaringAuthority : State → Authority
  | .asamblea => .presidentWithCongress
  | .sitio => .presidentWithCongress
  | .catastrofe => .presidentAlone
  | .emergencia => .presidentAlone

/-! ## Congress 5-day tacit approval rule (Art. 40 inciso 2) -/

inductive CongressAction where
  | approved (day : Nat)
  | rejected (day : Nat)
  | silent (daysElapsed : Nat)
  deriving DecidableEq, Repr

/-- Whether the President's proposal stands approved under Art. 40 inciso 2 (5-day clock). -/
def proposalApproved : CongressAction → Bool
  | .approved day => Nat.ble day 5
  | .rejected _ => false
  | .silent elapsed => Nat.ble 5 elapsed

/-- Congressional silence for five or more days counts as tacit approval. -/
theorem silent_five_days_approves {elapsed : Nat} (h : 5 ≤ elapsed) :
    proposalApproved (.silent elapsed) = true := by
  simp only [proposalApproved]
  exact Nat.ble_eq_true_of_le h

/-- Before five days have elapsed, silence does not yet approve the declaration. -/
theorem silent_before_five_not_approved {elapsed : Nat} (h : elapsed < 5) :
    proposalApproved (.silent elapsed) = false := by
  simp only [proposalApproved]
  exact Bool.eq_false_iff.mpr (fun k => by have := Nat.le_of_ble_eq_true k; omega)

/-- An explicit rejection by Congress blocks the declaration. -/
theorem rejection_blocks (day : Nat) : proposalApproved (.rejected day) = false := rfl

/-! ## Initial and renewal day limits (Arts. 40–42) -/

/-- Maximum initial period in days (`none` for `asamblea`, which lasts for the external war). -/
def initialMaxDays : State → Option Nat
  | .asamblea => none
  | .sitio => some 15
  | .catastrofe => some 365
  | .emergencia => some 15

/-- Maximum days the President can sustain a state without Congress's consent
(`0` for `asamblea`/`sitio`, `30` for `emergencia` = 15 + 15, `365` for `catastrofe`). -/
def unilateralMaxDays : State → Nat
  | .asamblea => 0
  | .sitio => 0
  | .emergencia => 30
  | .catastrofe => 365

/-- Duration in days of the `k`-th successive renewal of a state of emergency (`k ≥ 1`),
incorporating Ley 21.654 (2024): 15 days for renewals 1–5, 30 days from the 6th renewal onward. -/
def emergenciaRenewalDays (k : Nat) : Nat :=
  if k < 6 then 15 else 30

/-- Whether the `k`-th renewal of a state of emergency (`k ≥ 1`) requires Congress's consent
(Art. 42 inciso 1: only the 1st renewal is unilateral). -/
def emergenciaRenewalNeedsCongress (k : Nat) : Bool :=
  Nat.ble 2 k

/-- Cumulative maximum duration of a state of emergency after `k` renewals. -/
def emergenciaTotalDays : Nat → Nat
  | 0 => 15
  | k + 1 => emergenciaTotalDays k + emergenciaRenewalDays (k + 1)

theorem emergencia_unilateral_cap :
    emergenciaTotalDays 1 = 30 ∧
    emergenciaRenewalNeedsCongress 1 = false ∧
    emergenciaRenewalNeedsCongress 2 = true := by
  decide

theorem emergencia_sixth_renewal_doubles :
    emergenciaRenewalDays 5 = 15 ∧
    emergenciaRenewalDays 6 = 30 ∧
    emergenciaTotalDays 5 = 90 ∧
    emergenciaTotalDays 6 = 120 := by
  decide

/-- Closed form for cumulative emergency duration from the 5th renewal onward. -/
theorem emergencia_total_ge_five : ∀ k, 5 ≤ k → emergenciaTotalDays k = 90 + 30 * (k - 5)
  | 0, h => by omega
  | 1, h => by omega
  | 2, h => by omega
  | 3, h => by omega
  | 4, h => by omega
  | 5, _ => rfl
  | k + 6, _ => by
    have ih := emergencia_total_ge_five (k + 5) (by omega)
    change emergenciaTotalDays (k + 5) + emergenciaRenewalDays (k + 6) = 90 + 30 * (k + 6 - 5)
    rw [ih]
    simp only [emergenciaRenewalDays, show ¬ (k + 6 < 6) by omega, ↓reduceIte]
    omega

/-- In `catastrofe`, Congress may revoke after 180 days — strictly before the 1-year approval gate. -/
theorem catastrofe_revocation_before_renewal : 180 < unilateralMaxDays .catastrofe := by decide

/-! ## Suspendable vs. restrictable rights & non-derogable core (Art. 43) -/

inductive Right where
  | vida
  | integridad
  | debidoProceso
  | libertadPersonal
  | locomocion
  | reunion
  | trabajo
  | asociacion
  | comunicaciones
  | propiedad
  deriving DecidableEq, Repr

inductive Effect where
  | none
  | restrict
  | suspendOrRestrict
  deriving DecidableEq, Repr

/-- Core non-derogable rights never listed in Art. 43. -/
def isNonDerogable : Right → Bool
  | .vida => true
  | .integridad => true
  | .debidoProceso => true
  | _ => false

/-- Maximum constitutional interference authorized by Art. 43 for each state and right. -/
def effectOf : State → Right → Effect
  | .asamblea, .libertadPersonal => .suspendOrRestrict
  | .asamblea, .reunion => .suspendOrRestrict
  | .asamblea, .trabajo => .suspendOrRestrict
  | .asamblea, .asociacion => .restrict
  | .asamblea, .comunicaciones => .restrict
  | .asamblea, .propiedad => .restrict
  | .sitio, .locomocion => .restrict
  | .sitio, .reunion => .suspendOrRestrict
  | .catastrofe, .locomocion => .restrict
  | .catastrofe, .reunion => .restrict
  | .catastrofe, .propiedad => .restrict
  | .emergencia, .locomocion => .restrict
  | .emergencia, .reunion => .restrict
  | _, _ => .none

/-- **Non-derogable rights theorem.** Life (`vida`), physical and psychic integrity (`integridad`),
and due process (`debidoProceso`) can never be suspended or restricted in any state of exception. -/
theorem non_derogable_never_affected (s : State) (r : Right) (h : isNonDerogable r = true) :
    effectOf s r = .none := by
  cases s <;> cases r <;> simp_all [isNonDerogable, effectOf]

/-- Neither `catastrofe` nor `emergencia` can suspend any constitutional right. -/
theorem no_suspension_in_catastrofe_or_emergencia (r : Right) :
    effectOf .catastrofe r ≠ .suspendOrRestrict ∧ effectOf .emergencia r ≠ .suspendOrRestrict := by
  cases r <;> decide

/-- **Suspension requires Congress.** Every state capable of suspending a right requires
prior congressional agreement under Art. 40. -/
theorem suspension_requires_congress (s : State) (r : Right)
    (h : effectOf s r = .suspendOrRestrict) :
    declaringAuthority s = .presidentWithCongress := by
  cases s <;> cases r <;> simp_all [effectOf, declaringAuthority]

/-- `emergencia` is strictly the mildest state: every right it restricts is also restrictable
or suspendable in `catastrofe`. -/
theorem emergencia_subset_of_catastrofe (r : Right) (h : effectOf .emergencia r ≠ .none) :
    effectOf .catastrofe r ≠ .none := by
  cases r <;> simp_all [effectOf]

/-! ## Judicial review preservation (Art. 45 & Art. 40 inciso 3) -/

inductive ReviewTarget where
  | declarationFactualGrounds
  | particularRightsMeasure
  | provisionalPreCongressMeasure
  deriving DecidableEq, Repr

/-- Whether courts may review a target under Arts. 40 inciso 3 and 45 (since 2005). -/
def judicialReviewAvailable : State → ReviewTarget → Bool
  | _, .declarationFactualGrounds => false
  | _, .particularRightsMeasure => true
  | .asamblea, .provisionalPreCongressMeasure => true
  | .sitio, .provisionalPreCongressMeasure => true
  | .catastrofe, .provisionalPreCongressMeasure => true
  | .emergencia, .provisionalPreCongressMeasure => true

/-- Under Art. 45, judicial recourse against particular measures affecting constitutional rights
is preserved across all four states of exception. -/
theorem particular_measures_always_reviewable (s : State) :
    judicialReviewAvailable s .particularRightsMeasure = true := by
  cases s <;> rfl

/-- Historical transformation of Art. 45: in 1980 habeas corpus (Art. 21) and recurso de protección
were barred during states of exception; since 26 August 2005 judicial recourse is always guaranteed. -/
theorem amparo_barred_1980_guaranteed_since_2005 :
    a45.speaks 19800811 law!"El recurso de protección no procedera" = true ∧
    a45.speaks 20050826 law!"El recurso de protección no procedera" = false ∧
    a45.speaks 20050826 law!"recurrir ante las autoridades judiciales" = true ∧
    a45.speaks 20260416 law!"recurrir ante las autoridades judiciales" = true := by
  decide +kernel

end Carta.Exception
