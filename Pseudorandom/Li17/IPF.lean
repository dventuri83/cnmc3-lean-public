/-
# The inner product over any finite field, with an additive projection of the output

[Li17] computes `Z = IP(X₁, Y₁)` with the inner product two-source extractor ([Li17, Theorem
2.10], [CG88]). `LinExt/IP.lean` has it over a prime field with the output reduced mod `m`; for
the prime-free correlation breaker we need it over `𝔽_{2^q}`. Here: any finite field `α`, the
inner product on `α²` and an additive surjection `π : α →+ G` onto a finite abelian group (for us
`G = 𝔽₂^{m}`). For independent `X, Y` with min-entropies `k₁, k₂`, where `Y = g(V)` is a function
of some side information `V`,

  `dev(π(⟨X, Y⟩) | V) ≤ ½ |G| |α| 2^{-(k₁+k₂)/2} · mass`.

Proof: the Fourier bound on `G` (`dev_fourier_le`: the distance of a law on `G` from uniform is at
most half the sum of its nontrivial Fourier coefficients), then for each nontrivial character
`ψ` of `G`, `ψ ∘ π` is a nontrivial character of `α` and Cauchy-Schwarz with Parseval
(`parseval_IP`) bound the bias, as in `LinExt/IP.lean`.
-/
import Pseudorandom.LinExt.IP

open Finset

namespace Prob

open NMExt

section Fourier

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- Fourier inversion on a finite abelian group, for real weights. -/
lemma fourier_inv (b : G → ℝ) (z : G) :
    (Fintype.card G : ℂ) * (b z : ℂ) =
      ∑ ψ : AddChar G ℂ, (∑ z', (b z' : ℂ) * ψ z') * ψ (-z) := by
  simp_rw [sum_mul, mul_assoc, ← AddChar.map_add_eq_mul]
  rw [sum_comm]
  simp_rw [← mul_sum, AddChar.sum_apply_eq_ite]
  rw [sum_eq_single z]
  · simp [mul_comm]
  · intro z' _ hz'; rw [if_neg (by rw [← sub_eq_add_neg]; exact sub_ne_zero.2 hz'), mul_zero]
  · simp

/-- The distance of a law on `G` from uniform is at most half the sum of its nontrivial Fourier
coefficients (here without the `½`). -/
lemma dev_fourier_le (b : G → ℝ) :
    ∑ z, |b z - (∑ z', b z') / Fintype.card G| ≤
      ∑ ψ ∈ univ.filter (fun ψ : AddChar G ℂ => ψ ≠ 0), ‖∑ z', (b z' : ℂ) * ψ z'‖ := by
  have hG : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  set B : AddChar G ℂ → ℂ := fun ψ => ∑ z', (b z' : ℂ) * ψ z' with hB
  have hB0 : B 0 = ∑ z', (b z' : ℂ) := by simp [hB]
  have key : ∀ z, ((b z - (∑ z', b z') / Fintype.card G : ℝ) : ℂ) =
      (1 / Fintype.card G : ℂ) * ∑ ψ ∈ univ.filter (fun ψ : AddChar G ℂ => ψ ≠ 0),
        B ψ * ψ (-z) := by
    intro z
    have h1 := fourier_inv b z
    rw [← sum_filter_add_sum_filter_not univ (fun ψ : AddChar G ℂ => ψ ≠ 0)] at h1
    have h2 : ∑ ψ ∈ univ.filter (fun ψ : AddChar G ℂ => ¬ψ ≠ 0), B ψ * ψ (-z) =
        ∑ z', (b z' : ℂ) := by
      rw [show univ.filter (fun ψ : AddChar G ℂ => ¬ψ ≠ 0) = {0} by ext ψ; simp]
      simp [hB0]
    rw [h2] at h1
    have hG' : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast hG.ne'
    push_cast
    field_simp
    linear_combination h1
  calc ∑ z, |b z - (∑ z', b z') / Fintype.card G|
      = ∑ z, ‖((b z - (∑ z', b z') / Fintype.card G : ℝ) : ℂ)‖ := by
        refine sum_congr rfl fun z _ => ?_; rw [Complex.norm_real, Real.norm_eq_abs]
    _ ≤ ∑ _z : G, (1 / Fintype.card G : ℝ) *
          ∑ ψ ∈ univ.filter (fun ψ : AddChar G ℂ => ψ ≠ 0), ‖B ψ‖ := by
        refine sum_le_sum fun z _ => ?_
        rw [key, norm_mul]
        have : ‖(1 / Fintype.card G : ℂ)‖ = 1 / Fintype.card G := by
          rw [norm_div, norm_one, Complex.norm_natCast]
        rw [this]
        refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (sum_le_sum fun ψ _ => ?_))
          (by positivity)
        rw [norm_mul, AddChar.norm_apply, mul_one]
    _ = _ := by
        rw [sum_const, card_univ, nsmul_eq_mul, ← mul_assoc, mul_one_div_cancel hG.ne', one_mul]

end Fourier

section Field

variable {α : Type*} [Fintype α] [Field α] [DecidableEq α]

/-- The weighted bias: `Σ_y ν(y) |Σ_w a(w) χ(⟨w,y⟩)| ≤ |α| ‖ν‖₂ ‖a‖₂`. -/
lemma wbiasF_le (χ : AddChar α ℂ) (h : χ.IsNontrivial) (a ν : α × α → ℝ) (hν : ∀ y, 0 ≤ ν y) :
    ∑ y, ν y * ‖∑ w, (a w : ℂ) * χ (IP w y)‖ ≤
      Real.sqrt (∑ y, ν y ^ 2) * ((Fintype.card α : ℝ) * Real.sqrt (∑ w, a w ^ 2)) := by
  set F : α × α → ℝ := fun y => ‖∑ w, (a w : ℂ) * χ (IP w y)‖
  have cs : (∑ y, ν y * F y) ^ 2 ≤ (∑ y, ν y ^ 2) * ∑ y, F y ^ 2 :=
    sum_mul_sq_le_sq_mul_sq univ _ _
  have hp := parseval_IP χ h a
  have h0 : 0 ≤ ∑ y, ν y * F y := sum_nonneg fun y _ => mul_nonneg (hν y) (norm_nonneg _)
  rw [← Real.sqrt_sq h0, ← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ Fintype.card α),
    ← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (sum_nonneg fun y _ => sq_nonneg _)]
  refine Real.sqrt_le_sqrt (cs.trans ?_)
  rw [hp]

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

lemma isNontrivial_comp (π : α →+ G) (hπ : Function.Surjective π) (ψ : AddChar G ℂ)
    (hψ : ψ ≠ 0) : (ψ.compAddMonoidHom π).IsNontrivial := by
  obtain ⟨z, hz⟩ := (AddChar.isNontrivial_iff_ne_trivial ψ).2 hψ
  obtain ⟨x, rfl⟩ := hπ z
  exact ⟨x, by simpa using hz⟩

variable {Ω γ : Type*} [Fintype Ω] [Fintype γ] [DecidableEq γ]

/-- **The inner product over a finite field with an additive projection, strong in `V`.** -/
theorem ipF_dev (π : α →+ G) (hπ : Function.Surjective π) {P : Ω → ℝ} (hP : ∀ ω, 0 ≤ P ω)
    {X : Ω → α × α} {V : Ω → γ} (g : γ → α × α) (hI : Indep P X V) {k1 k2 : ℝ}
    (hX : MinEnt P X k1) (hY : MinEnt P (fun ω => g (V ω)) k2) :
    dev P (fun ω => π (IP (X ω) (g (V ω)))) V ≤
      (1 / 2) * ((Fintype.card G : ℝ) * Fintype.card α * (2 : ℝ) ^ (-((k1 + k2) / 2))) *
        mass P := by
  set M := mass P
  have hM0 : 0 ≤ M := mass_nonneg hP
  rcases hM0.lt_or_eq with hMp | hMz
  swap
  · have : dev P (fun ω => π (IP (X ω) (g (V ω)))) V = 0 := by
      unfold dev
      simp only [law_eq_zero_of_mass_zero hP hMz.symm, zero_div, sub_zero, abs_zero,
        sum_const_zero, mul_zero]
    rw [this, ← hMz]; simp
  have hGc : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  set a : α × α → ℝ := fun x => law P X x / M with ha
  set νV : γ → ℝ := fun v => law P V v with hνV
  set ν : α × α → ℝ := fun y => law P (fun ω => g (V ω)) y with hν
  have hνV0 : ∀ v, 0 ≤ νV v := fun v => law_nonneg hP V v
  have hν0 : ∀ y, 0 ≤ ν y := fun y => law_nonneg hP _ y
  have ha0 : ∀ x, 0 ≤ a x := fun x => div_nonneg (law_nonneg hP X x) hMp.le
  have hsa : ∑ x, a x = 1 := by
    simp only [ha, ← sum_div, sum_law]; exact div_self hMp.ne'
  have hsν : ∑ y, ν y = M := sum_law P _
  -- the joint law
  have hjoint : ∀ z v, law P (fun ω => (π (IP (X ω) (g (V ω))), V ω)) (z, v) =
      νV v * ∑ x, (if π (IP x (g v)) = z then a x else 0) := by
    intro z v
    have h1 := law_comp P (fun ω => (X ω, V ω))
      (fun xv : (α × α) × γ => (π (IP xv.1 (g xv.2)), xv.2)) (z, v)
    simp only at h1
    rw [h1, Fintype.sum_prod_type, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_eq_single v]
    · simp only [Prod.mk.injEq, and_true]
      split_ifs
      · have := hI x v
        simp only [ha, hνV] at this ⊢
        field_simp; linarith
      · simp
    · intro v' _ hv'; simp [hv']
    · simp
  have hdev : dev P (fun ω => π (IP (X ω) (g (V ω)))) V = (1 / 2) * ∑ v, νV v * ∑ z : G,
      |∑ x, (if π (IP x (g v)) = z then a x else 0) - (∑ x, a x) / Fintype.card G| := by
    unfold dev
    rw [sum_comm]
    congr 1
    refine sum_congr rfl fun v _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun z _ => ?_
    rw [hjoint, hsa, show law P V v = νV v * 1 by rw [mul_one], mul_div_assoc, ← mul_sub,
      abs_mul, abs_of_nonneg (hνV0 v)]
  rw [hdev]
  -- the Fourier bound for each `v`
  have hstep : ∀ v, ∑ z : G,
      |∑ x, (if π (IP x (g v)) = z then a x else 0) - (∑ x, a x) / Fintype.card G| ≤
      ∑ ψ ∈ univ.filter (fun ψ : AddChar G ℂ => ψ ≠ 0),
        ‖∑ w, (a w : ℂ) * (ψ.compAddMonoidHom π) (IP w (g v))‖ := by
    intro v
    set b : G → ℝ := fun z => ∑ x, if π (IP x (g v)) = z then a x else 0 with hb
    have e2 : ∑ z, b z = ∑ x, a x := by
      have := sum_push (fun x => π (IP x (g v))) a (fun _ => (1 : ℝ))
      simp only [mul_one] at this
      rw [← this]
    have e3 : ∀ ψ : AddChar G ℂ, ∑ z, (b z : ℂ) * ψ z =
        ∑ w, (a w : ℂ) * (ψ.compAddMonoidHom π) (IP w (g v)) := by
      intro ψ
      simp only [AddChar.compAddMonoidHom_apply]
      rw [← sum_push (fun w => π (IP w (g v))) (fun w => (a w : ℂ)) (fun t => ψ t)]
      refine sum_congr rfl fun t _ => ?_
      simp only [hb]; push_cast
      congr 1; refine sum_congr rfl fun w _ => ?_; split_ifs <;> simp
    have h := dev_fourier_le b
    rw [e2] at h
    simp_rw [e3] at h
    exact h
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
          simp only [ha]; rw [div_le_iff₀ hMp]; exact hX x
      _ = _ := by rw [← mul_sum, hsa, mul_one]
  have hgroup : ∀ f : α × α → ℝ, ∑ v, νV v * f (g v) = ∑ y, ν y * f y := by
    intro f
    simp only [hν, law_comp P V g]
    simp_rw [sum_mul, ite_mul, zero_mul]
    rw [sum_comm]
    exact sum_congr rfl fun v _ => by rw [sum_ite_eq]; simp [hνV]
  have hε : ∀ ψ : AddChar G ℂ, ψ ≠ 0 →
      ∑ v, νV v * ‖∑ w, (a w : ℂ) * (ψ.compAddMonoidHom π) (IP w (g v))‖ ≤
        Fintype.card α * (2 : ℝ) ^ (-((k1 + k2) / 2)) * M := by
    intro ψ hψ
    rw [hgroup (fun y => ‖∑ w, (a w : ℂ) * (ψ.compAddMonoidHom π) (IP w y)‖)]
    refine (wbiasF_le _ (isNontrivial_comp π hπ ψ hψ) a ν hν0).trans ?_
    have e : Real.sqrt ((2 : ℝ) ^ (-k2)) * Real.sqrt ((2 : ℝ) ^ (-k1)) =
        (2 : ℝ) ^ (-((k1 + k2) / 2)) := by
      rw [← Real.sqrt_mul (by positivity), ← Real.rpow_add (by norm_num), Real.sqrt_eq_rpow,
        ← Real.rpow_mul (by norm_num)]; ring_nf
    calc Real.sqrt (∑ y, ν y ^ 2) * ((Fintype.card α : ℝ) * Real.sqrt (∑ w, a w ^ 2))
        ≤ (Real.sqrt ((2 : ℝ) ^ (-k2)) * M) *
            ((Fintype.card α : ℝ) * Real.sqrt ((2 : ℝ) ^ (-k1))) :=
          mul_le_mul hsqν (mul_le_mul_of_nonneg_left hsqa (by positivity)) (by positivity)
            (by positivity)
      _ = Fintype.card α * (Real.sqrt ((2 : ℝ) ^ (-k2)) * Real.sqrt ((2 : ℝ) ^ (-k1))) * M := by
          ring
      _ = _ := by rw [e]
  have hcardf : ((univ.filter (fun ψ : AddChar G ℂ => ψ ≠ 0)).card : ℝ) ≤ Fintype.card G := by
    have := card_filter_le (univ : Finset (AddChar G ℂ)) (fun ψ => ψ ≠ 0)
    rw [card_univ, AddChar.card_eq] at this
    exact_mod_cast this
  calc (1 / 2) * ∑ v, νV v * ∑ z : G,
        |∑ x, (if π (IP x (g v)) = z then a x else 0) - (∑ x, a x) / Fintype.card G|
      ≤ (1 / 2) * ∑ v, νV v * ∑ ψ ∈ univ.filter (fun ψ : AddChar G ℂ => ψ ≠ 0),
          ‖∑ w, (a w : ℂ) * (ψ.compAddMonoidHom π) (IP w (g v))‖ := by
        gcongr with v
        · exact hνV0 v
        · exact hstep v
    _ = (1 / 2) * ∑ ψ ∈ univ.filter (fun ψ : AddChar G ℂ => ψ ≠ 0),
          ∑ v, νV v * ‖∑ w, (a w : ℂ) * (ψ.compAddMonoidHom π) (IP w (g v))‖ := by
        congr 1
        simp_rw [mul_sum]
        rw [sum_comm]
    _ ≤ (1 / 2) * ∑ _ψ ∈ univ.filter (fun ψ : AddChar G ℂ => ψ ≠ 0),
          Fintype.card α * (2 : ℝ) ^ (-((k1 + k2) / 2)) * M := by
        gcongr with ψ hψ
        exact hε ψ (mem_filter.1 hψ).2
    _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul]
        have : (0 : ℝ) ≤ Fintype.card α * (2 : ℝ) ^ (-((k1 + k2) / 2)) * M := by positivity
        nlinarith

end Field

end Prob
