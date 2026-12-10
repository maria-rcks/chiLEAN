import LeanCarta.Kernel.Search
import LeanCarta.Const.CapituloV
/-!
# Congress and Lawmaking (`Arts. 52, 53, 64, 66, 67, 73`)

Formal model of Chile's core legislative mechanics, anchored by verbatim `cite`s:
1. **Legislative quorums (`a66`)**: interpretive laws (`4/7` of members in office), organic
   constitutional laws and qualified-quorum laws (absolute majority of members in office since
   Ley 21.535 of January 2023), and ordinary laws (majority of members present).
2. **Delegated legislation / DFL (`a64`)**: 1-year maximum delegation cap and 11 constitutionally
   forbidden domains enforced by the Contraloría General de la República.
3. **Budget automatic enactment (`a67`)**: if Congress fails to dispatch the Budget Bill within
   60 days of submission, the President's submitted bill automatically takes effect; Congress
   may only reduce non-permanent expenditures and cannot alter revenue estimates.
4. **Presidential veto & 2/3 override (`a73`)**: 30-day veto window; Congress overrides rejected
   observations only by two-thirds of members *present* in both Chambers.
5. **Constitutional impeachment (`a52`, `a53`)**: absolute majority of deputies in office to
   impeach the President (without automatic suspension) vs. 2/3 of senators in office to convict
   (resulting in removal and a 5-year bar from public office), compared with simple-majority
   accusation (with immediate suspension) and absolute-majority conviction for ministers.
-/

namespace Carta.Congress

/-! ## 1. Legislative quorums (`a66`) -/

cite quorum_interpretativa : a66 at 20260416 says "Las normas legales que interpreten preceptos constitucionales necesitarán, para su aprobación, modificación o derogación, de las cuatro séptimas partes de los diputados y senadores en ejercicio."
cite quorum_organica_y_calificado : a66 at 20260416 says "Las normas legales a las cuales la Constitución confiere el carácter de ley orgánica constitucional y las leyes de quórum calificado se establecerán, modificarán o derogarán por la mayoría absoluta de los diputados y senadores en ejercicio."
cite quorum_ordinaria : a66 at 20260416 says "Las demás normas legales requerirán la mayoría de los miembros presentes de cada Cámara"

inductive LawKind where
  | interpretativa
  | organica
  | quorumCalificado
  | ordinaria
  deriving DecidableEq, Repr

/-- Whether `ayes` out of `present` members in a chamber of `inOffice` satisfy Art. 66. -/
def quorumMet (k : LawKind) (inOffice present ayes : Nat) : Prop :=
  match k with
  | .interpretativa => 4 * inOffice ≤ 7 * ayes ∧ ayes ≤ present ∧ present ≤ inOffice
  | .organica => inOffice < 2 * ayes ∧ ayes ≤ present ∧ present ≤ inOffice
  | .quorumCalificado => inOffice < 2 * ayes ∧ ayes ≤ present ∧ present ≤ inOffice
  | .ordinaria => present < 2 * ayes ∧ ayes ≤ present ∧ present ≤ inOffice

instance (k : LawKind) (inOffice present ayes : Nat) :
    Decidable (quorumMet k inOffice present ayes) := by
  cases k <;> dsimp only [quorumMet] <;> infer_instance

/-- After Ley 21.535 (2023), organic constitutional laws and qualified-quorum laws share
the exact same threshold (absolute majority of members in office). -/
theorem organica_iff_quorumCalificado (inOffice present ayes : Nat) :
    quorumMet .organica inOffice present ayes ↔ quorumMet .quorumCalificado inOffice present ayes :=
  Iff.rfl

/-- Strict hierarchy: any interpretive-law majority (`4/7` of in-office, with `inOffice > 0`)
satisfies the organic/qualified-quorum threshold (`> 1/2` of in-office). -/
theorem interpretativa_implies_organica {inOffice present ayes : Nat}
    (hne : 0 < inOffice) (h : quorumMet .interpretativa inOffice present ayes) :
    quorumMet .organica inOffice present ayes := by
  rcases h with ⟨h1, h2, h3⟩
  exact ⟨by omega, h2, h3⟩

/-- Any organic/qualified-quorum majority (`> 1/2` of in-office) implies an ordinary-law majority
(`> 1/2` of present). -/
theorem organica_implies_ordinaria {inOffice present ayes : Nat}
    (h : quorumMet .organica inOffice present ayes) :
    quorumMet .ordinaria inOffice present ayes := by
  rcases h with ⟨h1, h2, h3⟩
  exact ⟨by omega, h2, h3⟩

/-- Exact Art. 66 minimums in a full Cámara (155): 89 for interpretive laws, 78 for LOC/LQC. -/
theorem camara_legislative_thresholds :
    quorumMet .interpretativa 155 155 89 ∧
    (∀ p a, quorumMet .interpretativa 155 p a → 89 ≤ a) ∧
    quorumMet .organica 155 155 78 ∧
    (∀ p a, quorumMet .organica 155 p a → 78 ≤ a) := by
  refine ⟨by decide, ?_, by decide, ?_⟩
  · rintro p a ⟨h, _, _⟩; omega
  · rintro p a ⟨h, _, _⟩; omega

/-- Exact Art. 66 minimums in a full Senado (50): 29 for interpretive laws, 26 for LOC/LQC. -/
theorem senado_legislative_thresholds :
    quorumMet .interpretativa 50 50 29 ∧
    (∀ p a, quorumMet .interpretativa 50 p a → 29 ≤ a) ∧
    quorumMet .organica 50 50 26 ∧
    (∀ p a, quorumMet .organica 50 p a → 26 ≤ a) := by
  refine ⟨by decide, ?_, by decide, ?_⟩
  · rintro p a ⟨h, _, _⟩; omega
  · rintro p a ⟨h, _, _⟩; omega

/-- Ley 21.535 (27 January 2023) lowered organic constitutional laws from 4/7 to absolute majority. -/
theorem loc_lowered_in_2023 :
    a66.speaks 20220823 law!"ley orgánica constitucional requerirán, para su aprobación, modificación o derogación, de las cuatro séptimas partes" = true ∧
    a66.speaks 20230127 law!"ley orgánica constitucional y las leyes de quórum calificado se establecerán, modificarán o derogarán por la mayoría absoluta" = true := by
  decide +kernel

/-! ## 2. Delegated legislation / Decretos con Fuerza de Ley (`a64`) -/

cite dfl_one_year_cap : a64 at 20260416 says "durante un plazo no superior a un año sobre materias que correspondan al dominio de la ley."
cite dfl_forbidden_rights_and_quorums : a64 at 20260416 says "Esta autorización no podrá extenderse a la nacionalidad, la ciudadanía, las elecciones ni al plebiscito, como tampoco a materias comprendidas en las garantías constitucionales o que deban ser objeto de leyes orgánicas constitucionales o de quórum calificado."
cite dfl_forbidden_organs : a64 at 20260416 says "La autorización no podrá comprender facultades que afecten a la organización, atribuciones y régimen de los funcionarios del Poder Judicial, del Congreso Nacional, del Tribunal Constitucional ni de la Contraloría General de la República."
cite dfl_contraloria_review : a64 at 20260416 says "A la Contraloría General de la República corresponderá tomar razón de estos decretos con fuerza de ley, debiendo rechazarlos cuando ellos excedan o contravengan la autorización referida."

inductive DFLDomain where
  | ordinaryLaw
  | nacionalidad
  | ciudadania
  | elecciones
  | plebiscito
  | garantiasConstitucionales
  | leyOrganica
  | quorumCalificado
  | poderJudicial
  | congreso
  | tribunalConstitucional
  | contraloria
  deriving DecidableEq, Repr

structure DFLGrant where
  domain : DFLDomain
  durationDays : Nat
  deriving DecidableEq, Repr

/-- A delegation to issue a DFL is constitutionally valid under Art. 64 only on ordinary-law
domains and for at most one year (365 days). -/
def DFLGrant.valid (g : DFLGrant) : Prop :=
  g.domain = .ordinaryLaw ∧ g.durationDays ≤ 365

/-- Any delegation exceeding one year (365 days) violates Art. 64 inciso 1. -/
theorem dfl_exceeding_year_invalid {g : DFLGrant} (h : 365 < g.durationDays) : ¬ g.valid := by
  rintro ⟨_, hle⟩; omega

/-- Every non-ordinary domain enumerated in Art. 64 incisos 2–3 is barred regardless of duration. -/
theorem dfl_forbidden_domains_rejected (d : DFLDomain) (days : Nat) (h : d ≠ .ordinaryLaw) :
    ¬ (DFLGrant.mk d days).valid := by
  rintro ⟨hd, _⟩; exact h hd

/-- Ordinary-law delegations within 365 days are permitted. -/
theorem dfl_ordinary_within_year_valid {days : Nat} (h : days ≤ 365) :
    (DFLGrant.mk .ordinaryLaw days).valid :=
  ⟨rfl, h⟩

/-! ## 3. 60-day automatic budget enactment (`a67`) -/

cite budget_sixty_days : a67 at 20260416 says "si el Congreso no lo despachare dentro de los sesenta días contados desde su presentación, regirá el proyecto presentado por el Presidente de la República."
cite budget_congress_limits : a67 at 20260416 says "El Congreso Nacional no podrá aumentar ni disminuir la estimación de los ingresos; sólo podrá reducir los gastos contenidos en el proyecto de Ley de Presupuestos, salvo los que estén establecidos por ley permanente."

inductive BudgetOutcome where
  | enactedAsAmended
  | presidentsBillEnacted
  deriving DecidableEq, Repr

/-- Budget enactment outcome under Art. 67 inciso 1. -/
def resolveBudget (dispatched : Bool) (daysElapsed : Nat) : BudgetOutcome :=
  bif dispatched && Nat.ble daysElapsed 60 then .enactedAsAmended else .presidentsBillEnacted

/-- If Congress fails to dispatch the budget, the President's bill takes effect automatically. -/
theorem budget_auto_enacted_if_undispatched (days : Nat) :
    resolveBudget false days = .presidentsBillEnacted := rfl

/-- If dispatch occurs after day 60, the President's bill takes effect automatically. -/
theorem budget_auto_enacted_if_late {days : Nat} (h : 60 < days) :
    resolveBudget true days = .presidentsBillEnacted := by
  simp only [resolveBudget, Bool.true_and]
  have hb : Nat.ble days 60 = false :=
    Bool.eq_false_iff.mpr (fun k => by have := Nat.le_of_ble_eq_true k; omega)
  rw [hb]; rfl

/-- Congress's amended budget takes effect if and only if dispatched within 60 days. -/
theorem budget_amended_iff (dispatched : Bool) (days : Nat) :
    resolveBudget dispatched days = .enactedAsAmended ↔ dispatched = true ∧ days ≤ 60 := by
  cases dispatched with
  | false => simp [resolveBudget]
  | true =>
    simp only [resolveBudget, Bool.true_and, true_and]
    cases hb : Nat.ble days 60 with
    | false =>
      simp only [Bool.cond_false]
      constructor
      · intro h; cases h
      · intro hle; rw [Nat.ble_eq_true_of_le hle] at hb; cases hb
    | true =>
      simp only [Bool.cond_true]
      exact ⟨fun _ => Nat.le_of_ble_eq_true hb, fun _ => trivial⟩

/-- Congressional budget amendment rule (Art. 67 inciso 2): revenue estimate is fixed,
and variable expenditure may only be reduced. -/
def budgetAmendmentPermitted (presRev congRev presVarExp congVarExp : Nat) : Prop :=
  congRev = presRev ∧ congVarExp ≤ presVarExp

theorem budget_amendment_cannot_increase {pr cr pe ce : Nat} (h : pe < ce) :
    ¬ budgetAmendmentPermitted pr cr pe ce := by
  rintro ⟨_, hle⟩; omega

/-! ## 4. Presidential veto and 2/3 override (`a73`) -/

cite veto_thirty_days : a73 at 20260416 says "lo devolverá a la Cámara de su origen con las observaciones convenientes, dentro del término de treinta días."
cite veto_observations_approved : a73 at 20260416 says "Si las dos Cámaras aprobaren las observaciones, el proyecto tendrá fuerza de ley y se devolverá al Presidente para su promulgación."
cite veto_two_thirds_override : a73 at 20260416 says "e insistieren por los dos tercios de sus miembros presentes en la totalidad o parte del proyecto aprobado por ellas, se devolverá al Presidente para su promulgación."

/-- A presidential veto must be returned within 30 days (Art. 73 inciso 1). -/
def vetoTimely (days : Nat) : Prop := days ≤ 30

/-- Overriding rejected presidential observations requires 2/3 of members *present* (Art. 73 inciso 4). -/
def overrideCarries (present ayes : Nat) : Prop :=
  2 * present ≤ 3 * ayes ∧ ayes ≤ present

instance (p a : Nat) : Decidable (overrideCarries p a) :=
  inferInstanceAs (Decidable (_ ∧ _))

theorem late_veto_barred {days : Nat} (h : 30 < days) : ¬ vetoTimely days := by
  unfold vetoTimely; omega

/-- In a full Cámara (155 present), overriding a veto takes 104 votes; 52 deputies sustain the veto. -/
theorem veto_override_camara_155 :
    overrideCarries 155 104 ∧ (∀ a, overrideCarries 155 a → 104 ≤ a) ∧
    (∀ a, overrideCarries 155 a → 155 - a < 52) ∧ overrideCarries 155 (155 - 51) := by
  refine ⟨by decide, ?_, ?_, by decide⟩
  · rintro a ⟨h, _⟩; omega
  · rintro a ⟨h, _⟩; omega

/-- In a full Senado (50 present), overriding a veto takes 34 votes; 17 senators sustain the veto. -/
theorem veto_override_senado_50 :
    overrideCarries 50 34 ∧ (∀ a, overrideCarries 50 a → 34 ≤ a) ∧
    (∀ a, overrideCarries 50 a → 50 - a < 17) ∧ overrideCarries 50 (50 - 16) := by
  refine ⟨by decide, ?_, ?_, by decide⟩
  · rintro a ⟨h, _⟩; omega
  · rintro a ⟨h, _⟩; omega

/-- Overriding a presidential veto strictly exceeds an ordinary majority of members present. -/
theorem override_implies_simple_majority {present ayes : Nat} (hne : 0 < present)
    (h : overrideCarries present ayes) : present < 2 * ayes := by
  rcases h with ⟨h1, _⟩; omega

/-! ## 5. Constitutional impeachment / Acusación Constitucional (`a52`, `a53`) -/

cite accuse_president_quorum : a52 at 20260416 says "Para declarar que ha lugar la acusación en contra del Presidente de la República o de un gobernador regional se necesitará el voto de la mayoría de los diputados en ejercicio."
cite accuse_others_quorum_and_suspension : a52 at 20260416 says "En los demás casos se requerirá el de la mayoría de los diputados presentes y el acusado quedará suspendido en sus funciones desde el momento en que la Cámara declare que ha lugar la acusación."
cite convict_quorums : a53 at 20260416 says "La declaración de culpabilidad deberá ser pronunciada por los dos tercios de los senadores en ejercicio cuando se trate de una acusación en contra del Presidente de la República o de un gobernador regional, y por la mayoría de los senadores en ejercicio en los demás casos."
cite convict_removal_and_five_year_ban : a53 at 20260416 says "Por la declaración de culpabilidad queda el acusado destituido de su cargo, y no podrá desempeñar ninguna función pública, sea o no de elección popular, por el término de cinco años."

inductive ImpeachTarget where
  | president
  | regionalGovernor
  | ministerOrOther
  deriving DecidableEq, Repr

/-- Cámara de Diputados vote required to declare an impeachment admissible (Art. 52 N° 2). -/
def camaraAccuses (t : ImpeachTarget) (inOffice present ayes : Nat) : Prop :=
  match t with
  | .president | .regionalGovernor => inOffice < 2 * ayes ∧ ayes ≤ present ∧ present ≤ inOffice
  | .ministerOrOther => present < 2 * ayes ∧ ayes ≤ present ∧ present ≤ inOffice

/-- Senado vote required to convict as a jury (Art. 53 N° 1). -/
def senadoConvicts (t : ImpeachTarget) (inOffice ayes : Nat) : Prop :=
  match t with
  | .president | .regionalGovernor => 2 * inOffice ≤ 3 * ayes ∧ ayes ≤ inOffice
  | .ministerOrOther => inOffice < 2 * ayes ∧ ayes ≤ inOffice

/-- Whether approval of the accusation in the Cámara immediately suspends the official (Art. 52 N° 2). -/
def suspendedOnAccusation : ImpeachTarget → Bool
  | .president => false
  | .regionalGovernor => false
  | .ministerOrOther => true

/-- Years of statutory ban from all public office following Senate conviction (Art. 53 N° 1). -/
def impeachmentBanYears : Nat := 5

instance (t : ImpeachTarget) (i p a : Nat) : Decidable (camaraAccuses t i p a) := by
  cases t <;> dsimp only [camaraAccuses] <;> infer_instance

instance (t : ImpeachTarget) (i a : Nat) : Decidable (senadoConvicts t i a) := by
  cases t <;> dsimp only [senadoConvicts] <;> infer_instance

/-- Impeaching the President requires 78 deputies in office (absolute majority of 155)
and 34 senators in office (2/3 of 50). -/
theorem president_impeachment_thresholds :
    camaraAccuses .president 155 155 78 ∧
    (∀ p a, camaraAccuses .president 155 p a → 78 ≤ a) ∧
    senadoConvicts .president 50 34 ∧
    (∀ a, senadoConvicts .president 50 a → 34 ≤ a) := by
  refine ⟨by decide, ?_, by decide, ?_⟩
  · rintro p a ⟨h, _, _⟩; omega
  · rintro a ⟨h, _⟩; omega

/-- Convicting a Minister requires 26 senators in office (absolute majority of 50),
8 fewer votes than convicting the President (34). -/
theorem minister_vs_president_conviction :
    senadoConvicts .ministerOrOther 50 26 ∧
    (∀ a, senadoConvicts .ministerOrOther 50 a → 26 ≤ a) ∧
    ¬ senadoConvicts .president 50 26 ∧
    (34 - 26 = 8) := by
  refine ⟨by decide, ?_, by decide, rfl⟩
  rintro a ⟨h, _⟩; omega

/-- Unlike a Minister, the President is not suspended when the Cámara approves the accusation. -/
theorem president_not_suspended_on_accusation :
    suspendedOnAccusation .president = false ∧
    suspendedOnAccusation .ministerOrOther = true := ⟨rfl, rfl⟩

end Carta.Congress
