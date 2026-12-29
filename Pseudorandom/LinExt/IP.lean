/-
# The inner product two-source extractor ([Li23, Thm. 2.20]) in the toolkit

`IP(x, y) = x₁y₁ + x₂y₂` over `𝔽_n` (`n` prime), reduced mod `m`. For independent `X, Y` with
min-entropies `k₁, k₂`, the output is close to uniform given `Y`:
`dev ≤ ½ (m (6 ln n + 6) n 2^{-(k₁+k₂)/2} + m/n) · mass`.

The proof is [Li23]'s source [CG88] in Fourier form, with general (not flat) `Y`: for each
nontrivial character `ψ`, Cauchy-Schwarz and Parseval (`parseval_IP`) give
`Σ_y Pr[Y=y] |E ψ(IP(X,y))| ≤ n ‖P_X‖₂ ‖P_Y‖₂ ≤ n 2^{-(k₁+k₂)/2}`, and `dev_modM_le` turns the
character sums into the distance of the reduction mod `m` from uniform.

Difference from [Li23, Thm. 2.20]: the inner product is over `𝔽_n²` with `n` prime and the
output is reduced mod `m` (as in `NMExt/IPExt.lean`), instead of the inner product over
`𝔽_{2^{m}}^{n/m}`; the parameters are the same up to constants.
-/
import Pseudorandom.NMExt.IPExt
import Pseudorandom.Prob.MinEnt
import Pseudorandom.Prob.Indep

open Finset

namespace Prob

open NMExt

variable (n m : ℕ+) [Fact (n : ℕ).Prime]

/-- `dev_modM_le` for the law of `IP(W, y)`, `y` fixed. -/
lemma step_y (a : ZMod n × ZMod n → ℝ) (y : ZMod n × ZMod n) :
    ∑ z : ZMod m, |∑ w, (if redM n m (IP w y) = z then a w else 0) - (∑ w, a w) / m| ≤
      m * ∑ ψ ∈ univ.filter (fun ψ : AddChar (ZMod n) ℂ => ψ ≠ 0),
          Gm n m ψ * ‖∑ w, (a w : ℂ) * ψ (IP w y)‖ + |∑ w, a w| * ((m : ℝ) / n) := by
  set b : ZMod n → ℝ := fun t => ∑ w, if IP w y = t then a w else 0
  have e1 : ∀ z, ∑ t, (if redM n m t = z then b t else 0) =
      ∑ w, (if redM n m (IP w y) = z then a w else 0) := by
    intro z
    have := sum_push (fun w => IP w y) a (fun t => if redM n m t = z then (1 : ℝ) else 0)
    simp only [mul_ite, mul_one, mul_zero] at this
    rw [← this]
  have e2 : ∑ t, b t = ∑ w, a w := by
    have := sum_push (fun w => IP w y) a (fun _ => (1 : ℝ))
    simp only [mul_one] at this
    rw [← this]
  have e3 : ∀ ψ : AddChar (ZMod n) ℂ, ∑ t, (b t : ℂ) * ψ t = ∑ w, (a w : ℂ) * ψ (IP w y) := by
    intro ψ
    rw [← sum_push (fun w => IP w y) (fun w => (a w : ℂ)) (fun t => ψ t)]
    refine sum_congr rfl fun t _ => ?_
    simp only [b]; push_cast
    congr 1; refine sum_congr rfl fun w _ => ?_; split_ifs <;> simp
  have h := dev_modM_le n m b
  simp_rw [e1, e2, e3] at h
  exact h

/-- The weighted bias: `Σ_y ν(y) |Σ_w a(w) ψ(IP(w,y))| ≤ n ‖ν‖₂ ‖a‖₂`. -/
lemma wbias_le (χ : AddChar (ZMod n) ℂ) (h : χ.IsNontrivial) (a ν : ZMod n × ZMod n → ℝ)
    (hν : ∀ y, 0 ≤ ν y) :
    ∑ y, ν y * ‖∑ w, (a w : ℂ) * χ (IP w y)‖ ≤
      Real.sqrt (∑ y, ν y ^ 2) * ((n : ℝ) * Real.sqrt (∑ w, a w ^ 2)) := by
  set F : ZMod n × ZMod n → ℝ := fun y => ‖∑ w, (a w : ℂ) * χ (IP w y)‖
  have cs : (∑ y, ν y * F y) ^ 2 ≤ (∑ y, ν y ^ 2) * ∑ y, F y ^ 2 :=
    sum_mul_sq_le_sq_mul_sq univ _ _
  have hp := parseval_IP χ h a
  rw [ZMod.card] at hp
  have h0 : 0 ≤ ∑ y, ν y * F y := sum_nonneg fun y _ => mul_nonneg (hν y) (norm_nonneg _)
  rw [← Real.sqrt_sq h0, ← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ n), ← Real.sqrt_mul
    (by positivity), ← Real.sqrt_mul (sum_nonneg fun y _ => sq_nonneg _)]
  refine Real.sqrt_le_sqrt (cs.trans ?_)
  rw [hp]

variable {Ω : Type} [Fintype Ω]

/-- **The inner product extractor, strong in `Y`.** -/
theorem ip_dev_prob {P : Ω → ℝ} (hP : ∀ ω, 0 ≤ P ω) {X Y : Ω → ZMod n × ZMod n}
    (hI : Indep P X Y) {k1 k2 : ℝ} (hX : MinEnt P X k1) (hY : MinEnt P Y k2) :
    dev P (fun ω => redM n m (IP (X ω) (Y ω))) Y ≤
      (1 / 2) * ((m : ℝ) * (6 * Real.log n + 6) * n * (2 : ℝ) ^ (-((k1 + k2) / 2)) +
        (m : ℝ) / n) * mass P := by
  set M := mass P
  have hM0 : 0 ≤ M := mass_nonneg hP
  rcases hM0.lt_or_eq with hMp | hMz
  swap
  · -- zero mass
    have : dev P (fun ω => redM n m (IP (X ω) (Y ω))) Y = 0 := by
      unfold dev
      simp only [law_eq_zero_of_mass_zero hP hMz.symm, zero_div, sub_zero, abs_zero,
        sum_const_zero, mul_zero]
    rw [this, ← hMz]; simp
  set μ : ZMod n × ZMod n → ℝ := fun x => law P X x
  set ν : ZMod n × ZMod n → ℝ := fun y => law P Y y
  set a : ZMod n × ZMod n → ℝ := fun x => μ x / M
  have hν0 : ∀ y, 0 ≤ ν y := fun y => law_nonneg hP Y y
  have ha0 : ∀ x, 0 ≤ a x := fun x => div_nonneg (law_nonneg hP X x) hMp.le
  have hsa : ∑ x, a x = 1 := by
    simp only [a, ← sum_div, μ, sum_law]; exact div_self hMp.ne'
  have hsν : ∑ y, ν y = M := sum_law P Y
  -- the joint law
  have hjoint : ∀ z y, law P (fun ω => (redM n m (IP (X ω) (Y ω)), Y ω)) (z, y) =
      ν y * ∑ x, (if redM n m (IP x y) = z then a x else 0) := by
    intro z y
    have h1 := law_comp P (fun ω => (X ω, Y ω))
      (fun xy : (ZMod n × ZMod n) × (ZMod n × ZMod n) => (redM n m (IP xy.1 xy.2), xy.2)) (z, y)
    simp only at h1
    rw [h1, Fintype.sum_prod_type, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_eq_single y]
    · simp only [Prod.mk.injEq, and_true]
      split_ifs
      · have := hI x y
        simp only [a, μ, ν] at this ⊢
        field_simp; linarith
      · simp
    · intro y' _ hy'; simp [hy']
    · simp
  have hmarg : ∀ y, law P Y y = ν y * ∑ x, a x := by intro y; rw [hsa, mul_one]
  -- the distance, fibre by fibre
  have hdev : dev P (fun ω => redM n m (IP (X ω) (Y ω))) Y = (1 / 2) * ∑ y, ν y * ∑ z : ZMod m,
      |∑ x, (if redM n m (IP x y) = z then a x else 0) - (∑ x, a x) / m| := by
    unfold dev
    rw [sum_comm]
    congr 1
    refine sum_congr rfl fun y _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun z _ => ?_
    rw [hjoint, hmarg, ZMod.card, mul_div_assoc, ← mul_sub, abs_mul, abs_of_nonneg (hν0 y)]
  rw [hdev]
  have hG : ∀ ψ, 0 ≤ Gm n m ψ := Gm_nonneg n m
  -- the bias for each nontrivial character
  have hsqν : Real.sqrt (∑ y, ν y ^ 2) ≤ Real.sqrt ((2 : ℝ) ^ (-k2)) * M := by
    have : ∑ y, ν y ^ 2 ≤ (2 : ℝ) ^ (-k2) * M * M := by
      calc ∑ y, ν y ^ 2 ≤ ∑ y, (2 : ℝ) ^ (-k2) * M * ν y :=
            sum_le_sum fun y _ => by rw [sq]; exact mul_le_mul_of_nonneg_right (hY y) (hν0 y)
        _ = _ := by rw [← mul_sum, hsν]
    calc Real.sqrt (∑ y, ν y ^ 2) ≤ Real.sqrt ((2 : ℝ) ^ (-k2) * M * M) := Real.sqrt_le_sqrt this
      _ = _ := by rw [mul_assoc, Real.sqrt_mul (by positivity), Real.sqrt_mul_self hM0]
  have hsqa : Real.sqrt (∑ x, a x ^ 2) ≤ Real.sqrt ((2 : ℝ) ^ (-k1)) := by
    refine Real.sqrt_le_sqrt ?_
    calc ∑ x, a x ^ 2 ≤ ∑ x, (2 : ℝ) ^ (-k1) * a x := sum_le_sum fun x _ => by
          rw [sq]; refine mul_le_mul_of_nonneg_right ?_ (ha0 x)
          simp only [a]; rw [div_le_iff₀ hMp]; exact hX x
      _ = _ := by rw [← mul_sum, hsa, mul_one]
  have hε : ∀ ψ : AddChar (ZMod n) ℂ, ψ ≠ 0 → ∑ y, ν y * ‖∑ w, (a w : ℂ) * ψ (IP w y)‖ ≤
      n * (2 : ℝ) ^ (-((k1 + k2) / 2)) * M := by
    intro ψ hψ
    have hnt : ψ.IsNontrivial := (AddChar.isNontrivial_iff_ne_trivial ψ).2 hψ
    refine (wbias_le n ψ hnt a ν hν0).trans ?_
    have e : Real.sqrt ((2 : ℝ) ^ (-k2)) * Real.sqrt ((2 : ℝ) ^ (-k1)) =
        (2 : ℝ) ^ (-((k1 + k2) / 2)) := by
      rw [← Real.sqrt_mul (by positivity), ← Real.rpow_add (by norm_num), Real.sqrt_eq_rpow,
        ← Real.rpow_mul (by norm_num)]; ring_nf
    calc Real.sqrt (∑ y, ν y ^ 2) * ((n : ℝ) * Real.sqrt (∑ w, a w ^ 2))
        ≤ (Real.sqrt ((2 : ℝ) ^ (-k2)) * M) * ((n : ℝ) * Real.sqrt ((2 : ℝ) ^ (-k1))) :=
          mul_le_mul hsqν (mul_le_mul_of_nonneg_left hsqa (by positivity)) (by positivity)
            (by positivity)
      _ = n * (Real.sqrt ((2 : ℝ) ^ (-k2)) * Real.sqrt ((2 : ℝ) ^ (-k1))) * M := by ring
      _ = _ := by rw [e]
  -- sum over the fibres
  have hm : (0 : ℝ) < m := by exact_mod_cast m.pos
  calc (1 / 2) * ∑ y, ν y * ∑ z : ZMod m,
        |∑ x, (if redM n m (IP x y) = z then a x else 0) - (∑ x, a x) / m|
      ≤ (1 / 2) * ∑ y, ν y * (m * ∑ ψ ∈ univ.filter (fun ψ : AddChar (ZMod n) ℂ => ψ ≠ 0),
          Gm n m ψ * ‖∑ w, (a w : ℂ) * ψ (IP w y)‖ + |∑ w, a w| * ((m : ℝ) / n)) := by
        gcongr with y
        · exact hν0 y
        · exact step_y n m a y
    _ = (1 / 2) * (m * ∑ ψ ∈ univ.filter (fun ψ : AddChar (ZMod n) ℂ => ψ ≠ 0),
          Gm n m ψ * ∑ y, ν y * ‖∑ w, (a w : ℂ) * ψ (IP w y)‖ + M * ((m : ℝ) / n)) := by
        rw [hsa, abs_one, one_mul]
        congr 1
        simp only [mul_add, sum_add_distrib, ← sum_mul, hsν]
        congr 1
        simp_rw [mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun ψ _ => sum_congr rfl fun y _ => by ring
    _ ≤ (1 / 2) * (m * ∑ ψ ∈ univ.filter (fun ψ : AddChar (ZMod n) ℂ => ψ ≠ 0),
          Gm n m ψ * (n * (2 : ℝ) ^ (-((k1 + k2) / 2)) * M) + M * ((m : ℝ) / n)) := by
        gcongr with ψ hψ
        · exact hG ψ
        · exact hε ψ (mem_filter.1 hψ).2
    _ ≤ (1 / 2) * (m * ((6 * Real.log n + 6) * (n * (2 : ℝ) ^ (-((k1 + k2) / 2)) * M)) +
          M * ((m : ℝ) / n)) := by
        gcongr
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          fun ψ _ _ => hG ψ).trans (sum_Gm n m)) (by positivity)
    _ = _ := by ring

end Prob
