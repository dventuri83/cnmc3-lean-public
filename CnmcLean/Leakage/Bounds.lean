/-
# Leakage: the numerical bounds for the codes of Theorems 4.3 and 5.2 (Appendix A.6, "Our codes")
-/
import CnmcLean.Leakage.Proof
import CnmcLean.Explicit.Main

open Cnmc Cnmc.Explicit

namespace Paper

variable {t : ℕ} {M : Type}

/-- If there are at least two messages, then at least one state has at least two values. Here all the
states have the same alphabet `Q`. -/
lemma Code.nontrivial_state {Q : Type} (C : Code (fun _ : Fin t => Q) M) [Nontrivial M] :
    Nontrivial Q := by
  by_contra h
  rw [not_nontrivial_iff_subsingleton] at h
  obtain ⟨μ₀, μ₁, hne⟩ := exists_pair_ne M
  have key : ∀ μ, ∃ γ, C.Dec γ = some μ := by
    intro μ
    obtain ⟨γ, hγ⟩ := (C.Enc μ).support_nonempty
    refine ⟨γ, ?_⟩
    have h1 : C.Dec γ ∈ ((C.Enc μ).bind fun γ => PMF.pure (C.Dec γ)).support := by
      rw [PMF.mem_support_bind_iff]
      exact ⟨γ, hγ, by simp⟩
    have h2 : ((C.Enc μ).bind fun γ => PMF.pure (C.Dec γ)) = PMF.pure (some μ) := C.correct μ
    rw [h2, PMF.support_pure] at h1
    exact h1
  obtain ⟨γ₀, h0⟩ := key μ₀
  obtain ⟨γ₁, h1⟩ := key μ₁
  rw [Subsingleton.elim γ₁ γ₀, h0] at h1
  exact hne (Option.some.inj h1)

/-- The reduction for a code with one alphabet, and for all the three oracles: for the strong and for
the weak one, by Remark 2.4 with leakage. -/
lemma Code.IsSecure.leakage_all {Q : Type} {C : Code (fun _ : Fin t => Q) M} [Nontrivial M] {q : ℕ}
    {ε : ℝ} (h : C.IsSecure .superStrong (2 * q + 1) ε) (kind : Kind) (lam : ℕ) :
    C.IsLeakageSecure kind q lam (2 ^ lam * ε) := by
  have := C.nontrivial_state
  have h1 := h.leakage (by simp) lam
  cases kind with
  | superStrong => exact h1
  | strong => exact h1.strong
  | weak => exact h1.strong.weak

instance (k : ℕ) [NeZero k] : Nontrivial (Bits k) := inferInstanceAs (Nontrivial (Fin k → Bool))

/-- The two bounds for the codes of Theorem 4.3 (Appendix A.6, "Our codes"), from the bound `ε(q)`
of the theorem. -/
lemma leakage_of_cnm {Q : Type} {k : ℕ} (hk : 1 ≤ k) {C : Code (fun _ : Fin t => Q) (Bits k)}
    (hs : C.IsCNM .superStrong
      (fun q => min 1 ((2 : ℝ) ^ (1 - (k : ℝ)) + 10 * q * (2 : ℝ) ^ (-(2 * k : ℝ))))) :
    (∀ (kind : Kind) (q lam : ℕ), C.IsLeakageSecure kind q lam (2 ^ lam *
      min 1 ((2 : ℝ) ^ (1 - (k : ℝ)) + 10 * (2 * q + 1 : ℕ) * (2 : ℝ) ^ (-(2 * k : ℝ))))) ∧
    ∀ (kind : Kind) (q : ℕ), q < 2 ^ (k - 1) →
      C.IsLeakageSecure kind q (k / 2) ((2 : ℝ) ^ (4 - (((k + 1) / 2 : ℕ) : ℝ))) := by
  have : NeZero k := ⟨by omega⟩
  have h1 := fun (kind : Kind) (q lam : ℕ) => (hs (2 * q + 1)).leakage_all kind lam
  refine ⟨h1, fun kind q hq => (h1 kind q (k / 2)).mono le_rfl le_rfl ?_⟩
  have hq' : 2 * q + 1 ≤ 2 ^ k := by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [Nat.add_sub_cancel] at hq
    rw [pow_succ]; omega
  refine (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (error_le hq')) (by positivity)).trans
    (le_of_eq ?_)
  rw [← Real.rpow_natCast, ← Real.rpow_add (by norm_num)]
  congr 1
  have : ((k / 2 : ℕ) : ℝ) + (((k + 1) / 2 : ℕ) : ℝ) = k := by
    exact_mod_cast (by omega : k / 2 + (k + 1) / 2 = k)
  linarith

/-- From `(q, 2^{-x})`-security for all `q ≤ 2^x`, where `x ≥ 3`, to leakage security for
`q ≤ 2^{x/4}`, `λ ≤ x/4`, with error `2^{-x/4}`. -/
lemma leakage_rate {Q : Type} {C : Code (fun _ : Fin t => Q) M} [Nontrivial M] {x : ℝ} (hx : 3 ≤ x)
    (hs : ∀ q : ℕ, (q : ℝ) ≤ (2 : ℝ) ^ x → C.IsSecure .superStrong q ((2 : ℝ) ^ (-x)))
    (kind : Kind) (q lam : ℕ) (hq : (q : ℝ) ≤ (2 : ℝ) ^ (x / 4)) (hl : (lam : ℝ) ≤ x / 4) :
    C.IsLeakageSecure kind q lam ((2 : ℝ) ^ (-(x / 4))) := by
  have h1 : ((2 * q + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ x := by
    have e1 : (1 : ℝ) ≤ (2 : ℝ) ^ (x / 4) := Real.one_le_rpow (by norm_num) (by linarith)
    have e2 : (2 : ℝ) ^ (2 : ℝ) * (2 : ℝ) ^ (x / 4) ≤ (2 : ℝ) ^ x := by
      rw [← Real.rpow_add (by norm_num)]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have e3 : (2 : ℝ) ^ (2 : ℝ) = 4 := by norm_num
    rw [e3] at e2
    push_cast
    linarith
  refine ((hs _ h1).leakage_all kind lam).mono le_rfl le_rfl ?_
  rw [← Real.rpow_natCast, ← Real.rpow_add (by norm_num)]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

/-- The bound for the random code (Appendix A.6, "Our codes"), for `λ = ⌊n/192⌋`. -/
lemma leakage_random_bound (n q : ℕ) :
    (2 : ℝ) ^ (n / 192) * min 1 (2 * ((2 ^ n : ℕ) : ℝ) ^ (-(5 / 384 : ℝ)) +
      6 * ((2 * q + 1 : ℕ) : ℝ) * ((2 ^ n : ℕ) : ℝ) ^ (-(3 / 128 : ℝ))) ≤
    (2 : ℝ) ^ (1 - (n : ℝ) / 128) + 6 * (2 * q + 1) * (2 : ℝ) ^ (-(7 * (n : ℝ) / 384)) := by
  have e : ∀ x : ℝ, ((2 ^ n : ℕ) : ℝ) ^ x = (2 : ℝ) ^ (n * x) := by
    intro x
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  have h1 : (2 : ℝ) ^ (n / 192) ≤ (2 : ℝ) ^ ((n : ℝ) / 192) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by exact_mod_cast Nat.cast_div_le)
  refine (mul_le_mul h1 (min_le_right _ _) (le_min (by norm_num) (by positivity))
    (by positivity)).trans (le_of_eq ?_)
  have e1 : (2 : ℝ) ^ (1 - (n : ℝ) / 128) =
      2 * ((2 : ℝ) ^ ((n : ℝ) / 192) * (2 : ℝ) ^ (n * -(5 / 384 : ℝ))) := by
    rw [← Real.rpow_add (by norm_num), show 1 - (n : ℝ) / 128 =
      1 + ((n : ℝ) / 192 + n * -(5 / 384 : ℝ)) by ring, Real.rpow_add (by norm_num) 1, Real.rpow_one]
  have e2 : (2 : ℝ) ^ (-(7 * (n : ℝ) / 384)) =
      (2 : ℝ) ^ ((n : ℝ) / 192) * (2 : ℝ) ^ (n * -(3 / 128 : ℝ)) := by
    rw [← Real.rpow_add (by norm_num)]; congr 1; ring
  rw [e, e, e1, e2]
  push_cast
  ring

end Paper
