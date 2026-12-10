import LeanCarta.Kernel.Syntax
import LeanCarta.Kernel.History
/-!
# Capítulo XIII — BANCO CENTRAL

Generated from official BCN LeyChile snapshots (1980–2026) by `tools/gen_lean.py`.
-/

namespace Carta

def a108 : Article where
  id := "108"
  title := "Artículo 108"
  chapter := "CapXIII"
  adopted := some law!"Artículo 97.- Existirá un organismo autónomo, con patrimonio propio, de carácter técnico, denominado Banco Central, cuya composición, organización, funciones y atribuciones determinará una ley orgánica constitucional."
  edits := [
    ⟨.decreto 100, "refundido", 20050922, .splice 10 law!"97" law!"108"⟩]
  today := some law!"Artículo 108.- Existirá un organismo autónomo, con patrimonio propio, de carácter técnico, denominado Banco Central, cuya composición, organización, funciones y atribuciones determinará una ley orgánica constitucional."

def a109 : Article where
  id := "109"
  title := "Artículo 109"
  chapter := "CapXIII"
  adopted := some law!"Artículo 98.- El Banco Central sólo podrá efectuar operaciones con instituciones financieras, sean públicas o privadas. De manera alguna podrá otorgar a ellas su garantía, ni adquirir documentos emitidos por el Estado, sus organismos o empresas.\nNingún gasto público o préstamo podrá financiarse con créditos directos o indirectos del Banco Central.\nCon todo, en caso de guerra exterior o de peligro de ella, que calificará el Consejo de Seguridad Nacional, el Banco Central podrá obtener, otorgar o financiar créditos al Estado y entidades públicas o privadas.\nEl Banco Central no podrá adoptar ningún acuerdo que signifique de una manera directa o indirecta establecer normas o requisitos diferentes o discriminatorios en relación a personas, instituciones o entidades que realicen operaciones de la misma naturaleza."
  edits := [
    ⟨.decreto 100, "refundido", 20050922, .splice 10 law!"98" law!"109"⟩,
    ⟨.reforma 21253, "", 20200820, .splice 253 law!"" law!"Sin perjuicio de lo anterior, en situaciones excepcionales y transitorias, en las que así lo requiera la preservación del normal funcionamiento de los pagos internos y externos, el Banco Central podrá comprar durante un período determinado y vender, en el mercado secundario abierto, instrumentos de deuda emitidos por el Fisco, de conformidad a lo establecido en su ley orgánica constitucional.\n"⟩]
  today := some law!"Artículo 109.- El Banco Central sólo podrá efectuar operaciones con instituciones financieras, sean públicas o privadas. De manera alguna podrá otorgar a ellas su garantía, ni adquirir documentos emitidos por el Estado, sus organismos o empresas.\nSin perjuicio de lo anterior, en situaciones excepcionales y transitorias, en las que así lo requiera la preservación del normal funcionamiento de los pagos internos y externos, el Banco Central podrá comprar durante un período determinado y vender, en el mercado secundario abierto, instrumentos de deuda emitidos por el Fisco, de conformidad a lo establecido en su ley orgánica constitucional.\nNingún gasto público o préstamo podrá financiarse con créditos directos o indirectos del Banco Central.\nCon todo, en caso de guerra exterior o de peligro de ella, que calificará el Consejo de Seguridad Nacional, el Banco Central podrá obtener, otorgar o financiar créditos al Estado y entidades públicas o privadas.\nEl Banco Central no podrá adoptar ningún acuerdo que signifique de una manera directa o indirecta establecer normas o requisitos diferentes o discriminatorios en relación a personas, instituciones o entidades que realicen operaciones de la misma naturaleza."

def capituloXIII : List Article := [a108, a109]

theorem capituloXIII_ok : capituloXIII.all Article.ok = true := by decide +kernel
theorem capituloXIII_accounted : capituloXIII.all Article.accounted = true := by decide +kernel

end Carta
