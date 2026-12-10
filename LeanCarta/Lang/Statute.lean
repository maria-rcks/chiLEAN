import LeanCarta.Kernel.Cite
/-!
# External statutes (`statute`)

    statute locTc "Ley N° 17.997, LOC del Tribunal Constitucional, art. 1°" at 20260416
      source "https://www.bcn.cl/leychile/navegar?i=29352" page 1 sha "..."
      text "..."

Enters an external statute as an `Article` so it can be cited, searched, and
amended by `bill` alongside the Constitution.
-/
open Lean Elab Command

namespace Carta

structure SourceNote where
  url : String
  page : Nat
  sha : String
  deriving Repr, Inhabited

structure StatuteRecord where
  name : Name
  title : String
  day : Nat
  source : SourceNote
  deriving Inhabited

initialize statuteExt : SimplePersistentEnvExtension StatuteRecord (Array StatuteRecord) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := fun xs => xs.foldl (· ++ ·) #[]
  }

syntax (docComment)? "statute " ident str " at " num ppLine &"source " str &" page " num &" sha " str ppLine &"text " str : command

elab_rules : command
  | `($[$doc:docComment]? statute $n $t at $d source $u page $p sha $h text $w) => do
    elabCommand (← `($[$doc:docComment]? def $n : Article where
      id := $t
      title := $t
      chapter := ""
      adopted := none
      edits := [⟨.instrument $t, "", $d, .create (law!$w)⟩]
      today := some (law!$w)))
    modifyEnv (statuteExt.addEntry · {
      name := (← getCurrNamespace) ++ n.getId
      title := t.getString
      day := d.getNat
      source := ⟨u.getString, p.getNat, h.getString⟩
    })

end Carta
