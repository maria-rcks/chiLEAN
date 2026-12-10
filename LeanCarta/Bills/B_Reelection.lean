import LeanCarta.Lang.Lint
import LeanCarta.Charter
/-!
# Reforma constitucional: reelección presidencial inmediata por una sola vez

Amends Art. 25 inciso segundo to allow the President of the Republic to be
re-elected once for the immediately following four-year term.
-/
namespace Carta

bill Reelection "Reforma constitucional que habilita la reelección presidencial inmediata por una sola vez" at 20270101 where
  clause "único" in a25 replace "no podrá ser reelegido para el período siguiente" with "podrá ser reelegido por una sola vez para el período siguiente"

#lint Reelection
#test Reelection

end Carta
