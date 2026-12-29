module

-- Vendored from LeanAPAP (Yaël Dillies, Bhavik Mehta; Apache-2.0), https://github.com/YaelDillies/LeanAPAP, commit ca703d2

public import Mathlib.Analysis.RCLike.Basic

public section

namespace RCLike
variable {K : Type*} [RCLike K]

@[simp] lemma eNorm_ofReal (r : ℝ) : ‖(r : K)‖ₑ = ‖r‖ₑ := by simp [eNorm]

end RCLike
