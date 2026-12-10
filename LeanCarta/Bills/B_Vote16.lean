import LeanCarta.Lang.Lint
import LeanCarta.Charter
/-!
# Reforma constitucional: ciudadanía y sufragio a los 16 años

Lowers the constitutional threshold for Chilean citizenship and suffrage in
Art. 13 from eighteen (`dieciocho años de edad`) to sixteen
(`dieciséis años de edad`).
-/
namespace Carta

bill Vote16 "Reforma constitucional que rebaja la edad ciudadana y de sufragio a 16 años" at 20270101 where
  clause "único" in a13 replace "dieciocho años de edad" with "dieciséis años de edad"

#lint Vote16
#test Vote16

end Carta
