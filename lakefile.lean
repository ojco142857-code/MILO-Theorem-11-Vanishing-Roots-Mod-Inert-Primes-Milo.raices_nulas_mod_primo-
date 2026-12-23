import Lake
open Lake DSL

package «Teorema11RaicesNulasModPrimo» where
  leanOptions := #[
    ⟨`autoImplicit, false⟩
  ]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.36.0"

@[default_target]
lean_lib «Teorema11RaicesNulasModPrimo» where
  roots := #[`Teorema11RaicesNulasModPrimo, `Teorema11RaicesNulasModPrimoVerificado]
