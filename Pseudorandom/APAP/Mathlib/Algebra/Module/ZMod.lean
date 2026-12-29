module

-- Vendored from LeanAPAP (Yaël Dillies, Bhavik Mehta; Apache-2.0), https://github.com/YaelDillies/LeanAPAP, commit ca703d2

public import Pseudorandom.APAP.Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Group.AddChar
public import Mathlib.Algebra.Module.ZMod

public section

namespace AddChar
variable {R M : Type*} [Semiring R] {q : ℕ} [AddCommMonoid M] [Module (ZMod q) M] {γ : AddChar M R}
  {r : ZMod q} {x : M}

variable (γ r x) in
lemma map_zmod_smul [NeZero q] : γ (r • x) = γ x ^ r.val := by
  obtain _ | q := q
  · simp_all
  obtain ⟨n, hn⟩ := r
  simp [Nat.cast_smul_eq_nsmul, map_nsmul_eq_pow]

end AddChar
