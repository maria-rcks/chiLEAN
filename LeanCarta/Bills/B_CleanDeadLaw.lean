import LeanCarta.Lang.Lint
import LeanCarta.Charter
/-!
# Reforma de depuración constitucional: transitorias caducas y erratas

Cleans up dead and contradictory transitional provisions still standing in the
official 2026 BCN text:
* strikes `t12` (undated six-year term written for Ricardo Lagos in 2005,
  literally contradicting Art. 25's four-year term);
* strikes `t23` (2009 transitional rule on voluntary voting, superseded by
  Art. 15's compulsory suffrage under Ley 21.524);
* fixes the print typo `"Del equilibro entre"` -> `"Del equilibrio entre"` in `t31`;
* fixes the missing space `"18.695,orgánica"` -> `"18.695, orgánica"` in `t34`;
* strikes `a130` (the spent 2020 National Plebiscite clause), demonstrating how
  `#lint` catches every remaining live reference to `artículo 130` across
  Arts. 131, 143, and Disposiciones Transitorias 33ª, 37ª, 41ª, 42ª, and 51ª.
-/
namespace Carta

bill CleanDeadLaw "Reforma de depuración constitucional: deroga transitorias caducas y corrige erratas" at 20270101 where
  clause "1" strike t12
  clause "2" strike t23
  clause "3" in t31 replace "Del equilibro entre" with "Del equilibrio entre"
  clause "4" in t34 replace "18.695,orgánica" with "18.695, orgánica"
  clause "5" strike a130

#lint CleanDeadLaw
#test CleanDeadLaw

end Carta
