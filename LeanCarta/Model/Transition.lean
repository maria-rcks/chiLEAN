import LeanCarta.Kernel.Search
import LeanCarta.Const.CapituloI
import LeanCarta.Const.CapituloIV
import LeanCarta.Const.CapituloV
import LeanCarta.Const.CapituloVIII
import LeanCarta.Const.CapituloXI
import LeanCarta.Const.CapituloXII
import LeanCarta.Const.CapituloXV
import LeanCarta.Const.Pre2005
/-!
# Democratic Transition: From the 1980 Enclaves to 2026

Chile's 1980 Constitution embedded authoritarian enclaves that were dismantled
across three major constitutional milestones:
- `1980-08-11` (DL 3.464): original text with Art. 8 ideological ban, designated
  and life senators, military institutional-guarantor clause, self-convening COSENA,
  COSENA shield over military commanders, and barred judicial remedies in states of exception.
- `1989-08-17` (Ley 18.825): negotiated 54-point transition reform — repealed Art. 8 and
  Art. 118's double-Congress lock, and incorporated international human-rights treaties into Art. 5.
- `2005-08-26` (Ley 20.050): abolished life/designated senators, stripped the Armed Forces of
  the institutional-guarantor mandate (transferring it to all State organs in Art. 6), curtailed
  COSENA to an advisory body, restored civilian authority to retire military commanders, ended
  COSENA seats on the Constitutional Court, and guaranteed judicial recourse in states of exception.
- `2026-04-16` (current edition, incorporating Ley 21.481 of 2022): lowered the universal
  constitutional amendment quorum in Art. 127 to 4/7.

Every predicate below is computed directly from the kernel-verified historical text
and proved across all four milestones via `decide +kernel`.
-/

namespace Carta.Transition

def d1980 : Day := 19800811
def d1989 : Day := 19890817
def d2005 : Day := 20050826
def d2026 : Day := 20260416

def milestones : List Day := [d1980, d1989, d2005, d2026]

/-! ## Eight tracked enclaves and democratic safeguards -/

/-- Enclave 1: Art. 8 ban on doctrines founded on class struggle (`lucha de clases`). -/
def classStruggleBan (d : Day) : Bool :=
  a8.speaks d law!"lucha de clases"

/-- Enclave 2: Art. 49 (pre-2005 Art. 45) life senators (`con carácter vitalicio`). -/
def lifeSenators (d : Day) : Bool :=
  a49.speaks d law!"con carácter vitalicio"

/-- Enclave 3: Art. 101 (pre-2005 Art. 90) Armed Forces & Carabineros as institutional guarantors. -/
def armedForcesGuarantors (d : Day) : Bool :=
  a101.speaks d law!"garantizar el orden institucional"

/-- Enclave 4: Art. 106 (pre-2005 Art. 95) COSENA power to self-convene on request of two members. -/
def cosenaSelfConvene (d : Day) : Bool :=
  a106.speaks d law!"solicitud de dos de sus miembros"

/-- Enclave 5: Art. 104 (pre-2005 Art. 93) COSENA consent required to retire Armed Forces commanders. -/
def militaryCosenaShield (d : Day) : Bool :=
  a104.speaks d law!"con acuerdo del Consejo de Seguridad Nacional"

/-- Safeguard 1: Art. 5 duty of State organs to respect and promote ratified human-rights treaties. -/
def humanRightsTreaties (d : Day) : Bool :=
  a5.speaks d law!"tratados internacionales ratificados por Chile"

/-- Safeguard 2: Art. 45 guaranteed judicial recourse against exception measures affecting rights. -/
def exceptionJudicialGuarantee (d : Day) : Bool :=
  a45.speaks d law!"recurrir ante las autoridades judiciales"

/-- Safeguard 3: Art. 127 uniform 4/7 constitutional amendment quorum (Ley 21.481, 2022). -/
def reformFourSevenths (d : Day) : Bool :=
  a127.speaks d law!"cuatro séptimas partes"

/-- All five 1980 authoritarian enclaves on day `d`. -/
def enclaves (d : Day) : List Bool :=
  [classStruggleBan d, lifeSenators d, armedForcesGuarantors d,
   cosenaSelfConvene d, militaryCosenaShield d]

/-- All three democratic safeguards on day `d`. -/
def safeguards (d : Day) : List Bool :=
  [humanRightsTreaties d, exceptionJudicialGuarantee d, reformFourSevenths d]

/-- Combined 8-indicator constitutional profile on day `d`. -/
def profile (d : Day) : List Bool :=
  enclaves d ++ safeguards d

/-- Count of active 1980 enclaves on day `d`. -/
def enclaveCount (d : Day) : Nat :=
  (enclaves d).foldl (fun n b => bif b then n + 1 else n) 0

/-- Count of active democratic safeguards on day `d`. -/
def safeguardCount (d : Day) : Nat :=
  (safeguards d).foldl (fun n b => bif b then n + 1 else n) 0

/-! ## Exact transformation theorems across 1980, 1989, 2005, and 2026 -/

/-- In 1980, all five enclaves were active and none of the three safeguards stood in the text. -/
theorem profile_1980 :
    profile d1980 = [true, true, true, true, true, false, false, false] := by
  decide +kernel

/-- Ley 18.825 (1989) repealed Art. 8 and added Art. 5 human-rights treaties, leaving four enclaves intact. -/
theorem profile_1989 :
    profile d1989 = [false, true, true, true, true, true, false, false] := by
  decide +kernel

/-- Ley 20.050 (2005) dismantled all remaining enclaves and added Art. 45's judicial-recourse guarantee. -/
theorem profile_2005 :
    profile d2005 = [false, false, false, false, false, true, true, false] := by
  decide +kernel

/-- By 2026 (incorporating Ley 21.481 of 2022), zero enclaves remain and all three safeguards stand. -/
theorem profile_2026 :
    profile d2026 = [false, false, false, false, false, true, true, true] := by
  decide +kernel

/-- Enclave counts fell monotonically: 5 (1980) → 4 (1989) → 0 (2005) → 0 (2026). -/
theorem enclave_count_trajectory :
    milestones.map enclaveCount = [5, 4, 0, 0] := by
  decide +kernel

/-- Democratic safeguard counts rose monotonically: 0 (1980) → 1 (1989) → 2 (2005) → 3 (2026). -/
theorem safeguard_count_trajectory :
    milestones.map safeguardCount = [0, 1, 2, 3] := by
  decide +kernel

/-- Each of the 8 indicators across `[19800811, 19890817, 20050826, 20260416]`. -/
theorem trajectories_by_indicator :
    milestones.map classStruggleBan = [true, false, false, false] ∧
    milestones.map lifeSenators = [true, true, false, false] ∧
    milestones.map armedForcesGuarantors = [true, true, false, false] ∧
    milestones.map cosenaSelfConvene = [true, true, false, false] ∧
    milestones.map militaryCosenaShield = [true, true, false, false] ∧
    milestones.map humanRightsTreaties = [false, true, true, true] ∧
    milestones.map exceptionJudicialGuarantee = [false, false, true, true] ∧
    milestones.map reformFourSevenths = [false, false, false, true] := by
  decide +kernel

/-- **Constitutional baton pass (26 August 2005).** On the exact day Ley 20.050 removed
`"garantizar el orden institucional"` from the Armed Forces (Art. 101), it inserted those
exact words into Article 6 for *all* organs of the State. -/
theorem guarantor_handoff_2005 :
    milestones.map (fun d => a101.speaks d law!"garantizar el orden institucional") = [true, true, false, false] ∧
    milestones.map (fun d => a6.speaks d law!"garantizar el orden institucional") = [false, false, true, true] := by
  decide +kernel

/-- Companion institutional enclaves: 1980's double-Congress lock (`p118`) was repealed in 1989,
and COSENA's two seats on the Constitutional Court (`a92`) were abolished in 2005. -/
theorem companion_enclaves_dismantled :
    milestones.map (fun d => (p118.on d).isSome) = [true, false, false, false] ∧
    milestones.map (fun d => a92.speaks d law!"Consejo de Seguridad Nacional") = [true, true, false, false] := by
  decide +kernel

end Carta.Transition
