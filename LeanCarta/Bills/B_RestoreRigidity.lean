import LeanCarta.Lang.Lint
import LeanCarta.Charter
/-!
# Reforma constitucional: restablece el quórum de dos tercios (Art. 127)

Restores the supermajority quorum of two-thirds (`dos terceras partes`) in
Art. 127 for approving constitutional reform bills in each Chamber, reversing
the 2022 four-sevenths reduction (Ley 21.481).
-/
namespace Carta

bill RestoreRigidity "Reforma que restablece el quórum de dos tercios para reformar la Constitución" at 20270101 where
  clause "único" in a127 replace "cuatro séptimas partes" with "dos terceras partes"

#lint RestoreRigidity
#test RestoreRigidity

end Carta
