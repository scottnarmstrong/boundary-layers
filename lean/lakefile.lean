import Lake
open Lake DSL

/-! Lean formalization of three papers and a note on boundary layers in periodic homogenization. Mathlib is
the only direct package dependency, pinned to an exact commit. -/

package «BoundaryLayers» where
  leanOptions := #[
    ⟨`autoImplicit, false⟩,
    ⟨`relaxedAutoImplicit, false⟩,
    ⟨`linter.unusedVariables, true⟩,
    ⟨`linter.unusedSectionVars, true⟩,
    ⟨`linter.unusedSimpArgs, true⟩,
    ⟨`linter.unnecessarySimpa, true⟩,
    ⟨`linter.deprecated, true⟩
  ]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "065356127b1dc0016f66b7283ce0ce2c4055aa55"

/-- The formalization. -/
@[default_target]
lean_lib «BoundaryLayers» where
  globs := #[.andSubmodules `BoundaryLayers]

/-- The main theorems stated with Mathlib alone (`Challenge`, with one intentional `sorry` for each theorem),
and the modules of the library that prove them (`Solution`). -/
lean_lib «Comparator» where
  globs := #[.submodules `Comparator]
