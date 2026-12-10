import LeanCarta.Const
import LeanCarta.Kernel.Search
/-!
# Case Study 5: Bypassing Art. 65 Exclusive Initiative via Transitory Constitutional Reforms

Article 65 inc. 4 N° 6 reserves exclusive legislative initiative over `"seguridad social"`
to the President of the Republic (`iniciativa exclusiva`). Any ordinary bill initiated by
parliamentary motion (`moción`) on social security is constitutionally inadmissible, even
with unanimous votes in both chambers.

Article 127 inc. 1, however, lets members of Congress initiate constitutional reforms by
`"moción"` subject only to `"las limitaciones señaladas en el inciso primero del artículo 65"`
(signature caps) — omitting Art. 65 inc. 3–4 altogether. During 2020–2021, Congress used
this structural opening to enact pension-fund (AFP) withdrawals by parliamentary motion as
transitory constitutional provisions (`t39`, Ley 21.248; `t50`, Ley 21.330). Indeed, `t50`
opens with the explicit carve-out `"Sin perjuicio de lo dispuesto en el artículo 65, inciso
cuarto, número 6"`.
-/

namespace Carta.Cases.TransitoryBypass

/-! ## Verbatim Constitutional Citations -/

/-- Art. 65 inc. 4 reserves exclusive initiative to the President of the Republic. -/
cite a65_exclusive_header :
  a65 at 20260416 says "Corresponderá, asimismo, al Presidente de la República la iniciativa exclusiva para:"

/-- Art. 65 inc. 4 N° 6 covers all public and private social-security norms. -/
cite a65_social_security_clause :
  a65 at 20260416 says "Establecer o modificar las normas sobre seguridad social o que incidan en ella, tanto del sector público como del sector privado"

/-- Verbatim `"seguridad social"` witness in Art. 65 on 2026-04-16. -/
cite a65_seguridad_social : a65 at 20260416 says "seguridad social"

/-- Art. 127 inc. 1 permits constitutional reforms to be initiated by parliamentary `"moción"`. -/
cite a127_motion : a127 at 20260416 says "moción"

/-- Art. 127 inc. 1 imports only Art. 65 inc. 1 (sponsor limits), not Art. 65 inc. 4. -/
cite a127_only_inciso_primero :
  a127 at 20260416 says "por moción de cualquiera de los miembros del Congreso Nacional, con las limitaciones señaladas en el inciso primero del artículo 65"

/-- Art. 127 inc. 2 sets the constitutional reform quorum at 4/7 of sitting members. -/
cite a127_quorum_four_sevenths :
  a127 at 20260416 says "cuatro séptimas partes de los diputados y senadores en ejercicio"

/-- Art. 127 never mentions Art. 65 `"inciso cuarto"`. -/
theorem a127_omits_inciso_cuarto :
    a127.speaks 20260416 law!"inciso cuarto" = false := by
  decide +kernel

/-- Disposición Transitoria 39ª (Ley 21.248, 2020-07-30) enacted the first 10% AFP withdrawal. -/
cite t39_first_afp_withdrawal :
  t39 at 20260416 says "retirar hasta el 10 por ciento de los fondos acumulados en su cuenta de capitalización individual de cotizaciones obligatorias"

/-- Disposición Transitoria 50ª (Ley 21.330, 2021-04-28) expressly carved around Art. 65 inc. 4 N° 6. -/
cite t50_carveout_art65 :
  t50 at 20260416 says "Sin perjuicio de lo dispuesto en el artículo 65, inciso cuarto, número 6"

/-- Disposición Transitoria 50ª authorized a new 10% AFP withdrawal notwithstanding Art. 65. -/
cite t50_afp_withdrawal :
  t50 at 20260416 says "un nuevo retiro de hasta el 10 por ciento de los fondos acumulados"

/-- All three textual elements of the bypass stand together in the live 2026-04-16 Constitution. -/
theorem bypass_text_witnessed :
    a65.speaks edition law!"seguridad social" = true ∧
    a127.speaks edition law!"moción" = true ∧
    t50.speaks edition law!"Sin perjuicio de lo dispuesto en el artículo 65, inciso cuarto, número 6" = true :=
  ⟨Article.speaks_iff.mpr a65_seguridad_social,
   Article.speaks_iff.mpr a127_motion,
   Article.speaks_iff.mpr t50_carveout_art65⟩

/-! ## Formal Enactment Model: Ordinary Law vs. Transitory Constitutional Reform -/

/-- Who initiated the legislative bill (Art. 65 inc. 1 / Art. 127 inc. 1). -/
inductive Initiator where
  /-- Mensaje del Presidente de la República. -/
  | presidentInitiates
  /-- Moción parlamentaria. -/
  | parliamentaryMotion
  deriving DecidableEq, Repr

/-- Whether the bill touches a matter reserved to the President under Art. 65 inc. 3–4. -/
inductive SubjectMatter where
  | generalMatter
  | exclusiveMateria
  deriving DecidableEq, Repr

/-- Legislative vehicle selected in Congress. -/
inductive Vehicle where
  /-- Ordinary legislation subject to Art. 65 initiative gates. -/
  | ordinaryLaw
  /-- Transitory constitutional provision enacted via Art. 127. -/
  | transitoryReform
  deriving DecidableEq, Repr

/-- A legislative proposal specifying initiator, subject matter, vehicle, and chamber votes
    in the 155-seat Chamber of Deputies and 50-seat Senate. -/
structure Proposal where
  initiator : Initiator
  matter : SubjectMatter
  vehicle : Vehicle
  camaraVotes : Nat
  senadoVotes : Nat
  deriving DecidableEq, Repr

/-- Constitutional initiative admissibility:
    an ordinary law on `exclusiveMateria` requires `presidentInitiates` (Art. 65 inc. 3–4);
    a transitory constitutional reform admits `parliamentaryMotion` regardless of subject
    matter (Art. 127 inc. 1). -/
def Admissible (p : Proposal) : Prop :=
  match p.vehicle, p.matter, p.initiator with
  | .ordinaryLaw, .exclusiveMateria, .parliamentaryMotion => False
  | _, _, _ => True

/-- Chamber quorum requirement (155-seat Chamber of Deputies, 50-seat Senate):
    ordinary social-security legislation (LQC, Art. 19 N° 18 / Art. 66) requires absolute
    majority (`> 155 / 2` and `> 50 / 2`, i.e. 78 / 26); Art. 127 reform currently requires
    4/7 of sitting members (89 / 29). -/
def MeetsQuorum (p : Proposal) : Prop :=
  match p.vehicle with
  | .ordinaryLaw => 2 * p.camaraVotes > 155 ∧ 2 * p.senadoVotes > 50
  | .transitoryReform => 7 * p.camaraVotes ≥ 4 * 155 ∧ 7 * p.senadoVotes ≥ 4 * 50

/-- A proposal can be constitutionally enacted iff it passes both the initiative gate
    and the chamber quorum gate. -/
def Enactable (p : Proposal) : Prop :=
  Admissible p ∧ MeetsQuorum p

/-- No parliamentary motion on an Art. 65 exclusive subject (e.g. social security) can be
    enacted as an ordinary law, regardless of vote counts — even with unanimity (155 / 50). -/
theorem ordinary_blocked_without_president (c s : Nat) :
    ¬ Enactable ⟨.parliamentaryMotion, .exclusiveMateria, .ordinaryLaw, c, s⟩ := by
  rintro ⟨h, _⟩
  exact h

/-- By contrast, a presidential message on the same exclusive subject succeeds as an
    ordinary law once it clears absolute majority (78 deputies, 26 senators). -/
theorem president_enacts_ordinary (c s : Nat) (hc : c ≥ 78) (hs : s ≥ 26) :
    Enactable ⟨.presidentInitiates, .exclusiveMateria, .ordinaryLaw, c, s⟩ := by
  simp only [Enactable, Admissible, MeetsQuorum]
  refine ⟨trivial, ?_, ?_⟩ <;> omega

/-- Structural bypass theorem: the exact same parliamentary motion on `exclusiveMateria`
    that is unconditionally blocked as an ordinary law becomes constitutionally enactable
    as a transitory reform under Art. 127 whenever both chambers meet the 4/7 quorum (89 / 29). -/
theorem transitory_bypasses_art65 (c s : Nat) (hc : c ≥ 89) (hs : s ≥ 29) :
    ¬ Enactable ⟨.parliamentaryMotion, .exclusiveMateria, .ordinaryLaw, c, s⟩ ∧
    Enactable ⟨.parliamentaryMotion, .exclusiveMateria, .transitoryReform, c, s⟩ := by
  refine ⟨ordinary_blocked_without_president c s, ?_⟩
  simp only [Enactable, Admissible, MeetsQuorum]
  refine ⟨trivial, ?_, ?_⟩ <;> omega

/-- Even under the stricter pre-2022 3/5 quorum (93 deputies, 30 senators) in force when
    T39 (2020) and T50 (2021) passed, the Art. 127 bypass succeeded without the President. -/
theorem transitory_bypass_pre2022_threshold (c s : Nat) (hc : c ≥ 93) (hs : s ≥ 30) :
    ¬ Enactable ⟨.parliamentaryMotion, .exclusiveMateria, .ordinaryLaw, c, s⟩ ∧
    Enactable ⟨.parliamentaryMotion, .exclusiveMateria, .transitoryReform, c, s⟩ :=
  transitory_bypasses_art65 c s (by omega) (by omega)

/-- After Ley 21.481 (4/7 quorum), bypassing presidential exclusive initiative costs just
    11 extra deputies (89 vs. 78) and 3 extra senators (29 vs. 26), whereas even a unanimous
    155–50 ordinary parliamentary motion remains constitutionally blocked. -/
theorem bypass_vote_margin :
    Enactable ⟨.presidentInitiates, .exclusiveMateria, .ordinaryLaw, 78, 26⟩ ∧
    ¬ Enactable ⟨.parliamentaryMotion, .exclusiveMateria, .ordinaryLaw, 155, 50⟩ ∧
    Enactable ⟨.parliamentaryMotion, .exclusiveMateria, .transitoryReform, 89, 29⟩ ∧
    (89 - 78 = 11) ∧ (29 - 26 = 3) := by
  refine ⟨president_enacts_ordinary 78 26 (by omega) (by omega),
          ordinary_blocked_without_president 155 50,
          (transitory_bypasses_art65 89 29 (by omega) (by omega)).2,
          rfl, rfl⟩

end Carta.Cases.TransitoryBypass
