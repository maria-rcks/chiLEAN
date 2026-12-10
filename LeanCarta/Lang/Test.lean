import LeanCarta.Lang.Bill
/-!
# Constitutional invariants (`test` and `#test`)

    /-- Chile is a democratic republic. -/
    test republica_democratica : a4.speaks now law!"república democrática"

Declaring a `test` proves it holds of the current Constitution via `decide +kernel`.
Running `#test MiReforma` re-evaluates every declared test inside `MiReforma`'s
namespace using Lean's kernel (`Kernel.whnf`), reporting every constitutional
invariant the reform would break.
-/
open Lean Elab Command Meta Term

namespace Carta

structure TestRecord where
  name : Name
  doc : String
  stx : Syntax
  ns : Name
  deriving Inhabited

initialize testExt : SimplePersistentEnvExtension TestRecord (Array TestRecord) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := fun xs => xs.foldl (· ++ ·) #[]
  }

syntax docComment "test " ident " : " term : command

/-- Ask Lean's kernel to reduce a closed `Bool` expression. -/
def askKernel (e : Expr) : MetaM Bool := do
  let r ← ofExceptKernelException (Kernel.whnf (← getEnv) {} e)
  if r.isConstOf ``Bool.true then return true
  if r.isConstOf ``Bool.false then return false
  throwError "the kernel could not reduce test to true/false: {r}"

elab_rules : command
  | `($doc:docComment test $n : $t) => do
    elabCommand (← `($doc:docComment theorem $n : ($t : Bool) = true := by decide +kernel))
    let d ← getDocStringText doc
    modifyEnv (testExt.addEntry · {
      name := (← getCurrNamespace) ++ n.getId
      doc := d.trimAscii.toString
      stx := t
      ns := ← getCurrNamespace
    })

/-- Re-run every registered Charter test against the amended Constitution in bill `b`. -/
def runTests (b : Name) : CommandElabM (Nat × Array TestRecord) := do
  let ts := testExt.getState (← getEnv)
  let mut fell := #[]
  for t in ts do
    let ok ← liftTermElabM <| withTheReader Core.Context (fun c => {
      c with currNamespace := b, openDecls := .simple t.ns [] :: c.openDecls
    }) do
      let e ← elabTermEnsuringType t.stx (mkConst ``Bool)
      synthesizeSyntheticMVarsNoPostponing
      askKernel (← instantiateMVars e)
    unless ok do fell := fell.push t
  return (ts.size, fell)

elab "#test " b:ident : command => do
  let some r := (billExt.getState (← getEnv)).find? (fun r =>
      r.name == b.getId || r.name.isSuffixOf b.getId || b.getId.isSuffixOf r.name)
    | throwErrorAt b "no bill named {b.getId}"
  let (n, fell) ← runTests r.name
  let lines := fell.map (fun t => m!"  ✗ {t.name.componentsRev.head!}: {t.doc}")
  logInfo (m!"{r.title}\n{n} tests, {n - fell.size} still hold, {fell.size} would no longer:" ++
    (if fell.isEmpty then m!" none" else m!"\n" ++ MessageData.joinSep lines.toList m!"\n"))

end Carta
