module

-- Vendored from LeanAPAP (Yaël Dillies, Bhavik Mehta; Apache-2.0), https://github.com/YaelDillies/LeanAPAP, commit ca703d2

public import Mathlib.LinearAlgebra.Dimension.Finrank

public section

@[expose]
noncomputable def Submodule.finrank {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (s : Submodule R M) : ℕ := Module.finrank R s
