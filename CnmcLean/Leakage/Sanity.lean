/-
# A sanity check of the definition of leakage security

The 1-state code with `Σ = ℳ = {0,1}` and `Dec(x) = x` is broken by one bit of leakage and no
tampering query. We check that the definition sees this. For `q = 0` tampering queries and no
leakage the same code is perfectly secure (`idCode_secure_zero`), so the attack uses the leakage.
-/
import CnmcLean.Leakage.Def
import CnmcLean.Sanity

namespace Paper

theorem idCode_not_leakage_secure (kind : Kind) {ε : ℝ} (hε : ε < 1) :
    ¬ idCode.IsLeakageSecure kind 0 1 ε := by
  intro h
  -- ask for the state, and output the answer
  let a : LeakAlgorithm (fun _ : Fin 1 => Bool) Bool Bool 0 (1 + 0) :=
    .leak 0 1 (fun x _ => x) fun y => .output (y = some fun _ => true)
  have h1 := h false true (by simp) fun _ _ => PMF.pure a
  have hT : ∀ b, LeakTamper kind idCode (fun _ _ => PMF.pure a) false true b = PMF.pure b := by
    intro b
    change (PMF.pure _).bind (fun γ => (PMF.pure a).bind fun a => PMF.pure _) = _
    rw [PMF.pure_bind, PMF.pure_bind]
    cases b <;> simp [a, LeakAlgorithm.run, leakOracle, funext_iff]
  unfold Code.leakAdvantage at h1
  rw [hT, hT] at h1
  norm_num [PMF.pure_apply] at h1
  linarith

theorem idCode_secure_zero (kind : Kind) : idCode.IsSecure kind 0 0 := by
  intro μ₀ μ₁ _ A
  have hT : ∀ b, Tamper kind idCode A μ₀ μ₁ b = (A μ₀ μ₁).bind fun a => match a with
      | .output o => PMF.pure o := by
    intro b
    change (PMF.pure _).bind (fun γ => (A μ₀ μ₁).bind fun a => PMF.pure _) = _
    rw [PMF.pure_bind]
    refine congrArg (PMF.bind _) (funext fun a => ?_)
    cases a
    rfl
  unfold Code.advantage
  rw [hT, hT, sub_self, abs_zero]

end Paper
