/-
# Choice of the parameters, and the modified extractor from (L1) and (L2) (Definition C.27 and Theorem C.28)
-/
import CnmcLean.Explicit.ExtFamily

open Finset Filter

namespace Cnmc

namespace Explicit

/-! ### Asymptotic helpers -/

lemma ev_lin (c a : ℝ) (ha : 0 < a) : ∀ᶠ n : ℕ in atTop, c ≤ a * n := by
  refine eventually_atTop.2 ⟨⌈c / a⌉₊, fun n hn => ?_⟩
  have : c / a ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast hn)
  rwa [div_le_iff₀ ha, mul_comm] at this

lemma ev_exp (A δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, A * ((n : ℝ) + 1) ≤ (2 : ℝ) ^ (δ * n) := by
  set c := Real.log 2 * δ
  have hc : 0 < c := mul_pos (Real.log_pos (by norm_num)) hδ
  filter_upwards [ev_lin 1 1 one_pos, ev_lin (4 * |A|) (c ^ 2) (by positivity)] with n h1 h2
  rw [one_mul] at h1
  rw [Real.rpow_def_of_pos (by norm_num), ← mul_assoc]
  have hq := Real.quadratic_le_exp_of_nonneg (by positivity : 0 ≤ c * n)
  have hA : A * ((n : ℝ) + 1) ≤ |A| * ((n : ℝ) + 1) :=
    mul_le_mul_of_nonneg_right (le_abs_self A) (by positivity)
  have : |A| * ((n : ℝ) + 1) ≤ (c * n) ^ 2 / 2 := by
    have : (c * n) ^ 2 / 2 = c ^ 2 * n * n / 2 := by ring
    rw [this]
    nlinarith [abs_nonneg A]
  have : 0 ≤ 1 + c * n := by positivity
  linarith

lemma ev_log (C δ : ℝ) (hC : 0 < C) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, C * Real.logb 2 n ≤ δ * n := by
  filter_upwards [ev_exp 1 (δ / C) (div_pos hδ hC), ev_lin 1 1 one_pos] with n h1 h2
  rw [one_mul] at h1 h2
  have hn : (0 : ℝ) < n := by linarith
  have : Real.logb 2 n ≤ δ / C * n := by
    rw [← Real.logb_rpow (b := 2) (x := δ / C * n) (by norm_num) (by norm_num)]
    exact Real.logb_le_logb_of_le (by norm_num) hn (by linarith)
  calc C * Real.logb 2 n ≤ C * (δ / C * n) := mul_le_mul_of_nonneg_left this hC.le
    _ = δ * n := by field_simp

lemma two_rpow_le {a b : ℝ} (h : a ≤ b) : (2 : ℝ) ^ a ≤ 2 ^ b :=
  Real.rpow_le_rpow_of_exponent_le (by norm_num) h

/-! ### Structural helpers -/

/-- An additive surjection `𝔽_{2^a} → 𝔽_{2^b}` for `b ≤ a` (the projection `π` of Lemma C.26). -/
lemma exists_addSurj {a b : ℕ} (hb : b ≤ a) (ha : a ≠ 0) (hb0 : b ≠ 0) :
    ∃ π : GaloisField 2 a →+ GaloisField 2 b, Function.Surjective π := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let bL := Module.finBasisOfFinrankEq (ZMod 2) (GaloisField 2 a) (GaloisField.finrank 2 ha)
  let bK := Module.finBasisOfFinrankEq (ZMod 2) (GaloisField 2 b) (GaloisField.finrank 2 hb0)
  let ρ : (Fin a → ZMod 2) →+ (Fin b → ZMod 2) :=
    { toFun := fun v i => v (Fin.castLE hb i)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  refine ⟨bK.equivFun.symm.toLinearMap.toAddMonoidHom.comp
    (ρ.comp bL.equivFun.toLinearMap.toAddMonoidHom), fun w => ?_⟩
  refine ⟨bL.equivFun.symm (fun i => if h : i.val < b then bK.equivFun w ⟨i, h⟩ else 0), ?_⟩
  simp only [AddMonoidHom.coe_comp, Function.comp_apply, LinearMap.toAddMonoidHom_coe,
    LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
  apply bK.equivFun.injective
  rw [LinearEquiv.apply_symm_apply]
  funext i
  simp [ρ, Fin.castLE]

/-- A balanced bit: the first one. -/
lemma bit_balanced {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    ∃ f : Bits ℓ → Bool, ∀ b, (univ.filter fun o => f o = b).card * 2 = Fintype.card (Bits ℓ) := by
  have hs : ℓ = 1 + (ℓ - 1) := by omega
  let z0 : Bits 1 := fun _ => false
  refine ⟨fun o => decide ((splitBits 1 (ℓ - 1) hs o).1 = z0), fun b => ?_⟩
  have h1 := card_trunc_fiber hs z0
  rw [card_bits]
  have htot := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Bits ℓ)))
    (fun o => (splitBits 1 (ℓ - 1) hs o).1 = z0)
  rw [Finset.card_univ, card_bits] at htot
  cases b
  · have : (univ.filter fun o : Bits ℓ => decide ((splitBits 1 (ℓ - 1) hs o).1 = z0) = false) =
        univ.filter fun o => ¬ (splitBits 1 (ℓ - 1) hs o).1 = z0 := by
      ext o; simp
    rw [this]; omega
  · have : (univ.filter fun o : Bits ℓ => decide ((splitBits 1 (ℓ - 1) hs o).1 = z0) = true) =
        univ.filter fun o => (splitBits 1 (ℓ - 1) hs o).1 = z0 := by
      ext o; simp
    rw [this]; omega

/-- Marginal bounds from a bound on point masses, through a coordinate map. -/
lemma marg_le {T β γ' : Type*} [Fintype T] [Fintype β] [DecidableEq β] [Fintype γ']
    (φ : T ≃ β × γ') (p : T → ℝ) {M : ℝ} (hM : ∀ x, p x ≤ M) (b : β) :
    (∑ x, if (φ x).1 = b then p x else 0) ≤ Fintype.card γ' * M := by
  rw [← Equiv.sum_comp φ.symm]
  simp only [Equiv.apply_symm_apply]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single b]
  · simp only [ite_true]
    calc _ ≤ ∑ _c : γ', M := Finset.sum_le_sum fun c _ => hM _
      _ = _ := by simp
  · intro b' _ hb'; simp [hb']
  · simp

/-! ### The error of Theorem C.28(i), as an inequality between real numbers -/

lemma rpow_mul_rpow (a b : ℝ) : (2 : ℝ) ^ a * 2 ^ b = 2 ^ (a + b) :=
  (Real.rpow_add (by norm_num) a b).symm

lemma two_mul_rpow (X : ℝ) : (2 : ℝ) * 2 ^ X = 2 ^ (1 + X) := by
  rw [← rpow_mul_rpow, Real.rpow_one]

lemma four_mul_rpow (X : ℝ) : (4 : ℝ) * 2 ^ X = 2 ^ (2 + X) := by
  rw [← rpow_mul_rpow]; norm_num

/-- The sum of the errors in Step 5 is at most `2^{-c₀n/2}`, for `c₀ = min(α/24, ρ/(2C), β_ie)`. -/
lemma error_arith {n n1 r Dm α ρ C cie c0 s B εc εe εH cK : ℝ} (hρ : ρ = 1 / 200) (hn0 : 0 ≤ n)
    (hα0 : 0 < α) (hαρ : α ≤ ρ / 51) (hc0α : c0 ≤ α / 24)
    (hc0C : c0 ≤ ρ / (2 * C)) (hc0e : c0 ≤ cie) (hn1 : α * n - 1 ≤ n1)
    (hr : α * n / 4 - 1 ≤ r) (hr' : r ≤ α * n / 4) (hDm0 : 0 ≤ Dm) (hDm : Dm ≤ n + 1)
    (hA6 : 14 * (n + 1) ≤ (2 : ℝ) ^ (c0 / 2 * n))
    (hs : s = 2 ^ (n - n1) * 2 ^ (-((1 - α / 3) * n))) (hB : B = 2 ^ ((r + n1) / 2) * s)
    (hεc : εc = 2 ^ (-(ρ * n / (2 * C)))) (hεe : εe = 2 ^ (-(cie * n)))
    (hεH : εH = 2 ^ (-(ρ * n / 100))) (hcK : cK = 2 ^ r) :
    1 / 2 * (2 * (Dm / cK + B + 4 * εH + εc + εe)) ≤ (2 : ℝ) ^ (-(c0 / 2 * n)) := by
  subst hs hB hεc hεe hεH hcK
  have hE0 : (0 : ℝ) < 2 ^ (-(c0 * n)) := by positivity
  have t1 : Dm / 2 ^ r ≤ 2 * (n + 1) * 2 ^ (-(c0 * n)) := by
    have : (2 : ℝ) ^ (-r) ≤ 2 * 2 ^ (-(c0 * n)) := by
      rw [two_mul_rpow]; apply two_rpow_le; nlinarith
    rw [div_eq_mul_inv, ← Real.rpow_neg (by norm_num)]
    calc Dm * 2 ^ (-r) ≤ (n + 1) * (2 * 2 ^ (-(c0 * n))) :=
          mul_le_mul hDm this (by positivity) (by positivity)
      _ = _ := by ring
  have t2 : (2 : ℝ) ^ ((r + n1) / 2) * (2 ^ (n - n1) * 2 ^ (-((1 - α / 3) * n))) ≤
      2 * 2 ^ (-(c0 * n)) := by
    rw [rpow_mul_rpow, rpow_mul_rpow, two_mul_rpow]; apply two_rpow_le; nlinarith
  have t3 : (2 : ℝ) ^ (-(ρ * n / (2 * C))) ≤ 2 ^ (-(c0 * n)) := by
    apply two_rpow_le
    have h1 : c0 * n ≤ ρ / (2 * C) * n := mul_le_mul_of_nonneg_right hc0C hn0
    have h2 : ρ / (2 * C) * n = ρ * n / (2 * C) := by ring
    linarith
  have t4 : (2 : ℝ) ^ (-(cie * n)) ≤ 2 ^ (-(c0 * n)) := by
    apply two_rpow_le; nlinarith
  have t5 : (2 : ℝ) ^ (-(ρ * n / 100)) ≤ 2 ^ (-(c0 * n)) := by
    apply two_rpow_le
    have h1 : c0 * n ≤ ρ / 100 * n := mul_le_mul_of_nonneg_right (by linarith) hn0
    linarith
  have hsum : 1 / 2 * (2 * (Dm / 2 ^ r + 2 ^ ((r + n1) / 2) * (2 ^ (n - n1) *
      2 ^ (-((1 - α / 3) * n))) + 4 * 2 ^ (-(ρ * n / 100)) + 2 ^ (-(ρ * n / (2 * C))) +
      2 ^ (-(cie * n)))) ≤ 14 * (n + 1) * 2 ^ (-(c0 * n)) := by
    nlinarith
  refine hsum.trans ?_
  have : (2 : ℝ) ^ (-(c0 / 2 * n)) = 2 ^ (c0 / 2 * n) * 2 ^ (-(c0 * n)) := by
    rw [rpow_mul_rpow]; congr 1; ring
  rw [this]
  exact mul_le_mul_of_nonneg_right hA6 hE0.le

lemma cast_two_pow (m : ℕ) : (((2 : ℕ) ^ m : ℕ) : ℝ) = (2 : ℝ) ^ (m : ℝ) := by
  rw [Real.rpow_natCast]; push_cast; rfl

/-! ### The cited results with their constants -/

/-- (L1) with its constants: [Li23, Lemma 5.1] gives a constant `C > 1`, and its output length
`Ω(d)` gives `c_v > 0`. -/
def CitedL1 : Prop := ∃ C cv : ℝ, 1 < C ∧ 0 < cv ∧ CorrelationBreaker C cv

/-- (L2) with its constants: [Li17, Theorem 7.5] gives `0 < α < 1`, and `d = O(log(n/ε))` gives
`C_ie > 0`. -/
def CitedL2 : Prop := ∃ αie Cie : ℝ, 0 < αie ∧ αie < 1 ∧ 0 < Cie ∧ SeededExtractor αie Cie

/-! ### The cited results as objects, and the extractor of Definition C.27 as a formula in them -/

/-- (L1) as an object: a family of correlation breakers `cb d a ε`, of output length `len d a ε`,
with the properties of [Li23, Lemma 5.1] for `d ≥ d₀`. `CorrelationBreaker C cv` holds iff such a
family exists (`CorrelationBreaker.fam`, `CBFam.correlationBreaker`). -/
structure CBFam (C cv : ℝ) where
  d₀ : ℕ
  len : ℕ → ℕ → ℝ → ℕ
  cb : ∀ (d a : ℕ) (ε : ℝ), (Fin d → Bool) → (Fin d → Bool) → (Fin a → Bool) → (Fin (len d a ε) → Bool)
  spec : ∀ d : ℕ, d₀ ≤ d → ∀ (a : ℕ) (ε : ℝ), 0 < ε → ε < 1 / 2 →
    C * (a + Real.logb 2 (1 / ε)) ≤ d → cv * d ≤ len d a ε ∧ IsStrongCB (cb d a ε) (0.9 * d) ε

/-- (L2) as an object: a family of seeded extractors `ext n ε` with seed length `seed n ε`, with
the properties of [Li17, Theorem 7.5] for `n ≥ n₀`. `SeededExtractor αie Cie` holds iff such a
family exists (`SeededExtractor.fam`, `IEFam.seededExtractor`). -/
structure IEFam (αie Cie : ℝ) where
  n₀ : ℕ
  seed : ℕ → ℝ → ℕ
  ext : ∀ (n : ℕ) (ε : ℝ), (Fin n → Bool) → (Fin (seed n ε) → Bool) → (Fin (3 * seed n ε / 10) → Bool)
  spec : ∀ n : ℕ, n₀ ≤ n → ∀ ε : ℝ, (2 : ℝ) ^ (-(αie * n)) < ε → ε < 1 →
    (seed n ε : ℝ) ≤ Cie * Real.logb 2 (n / ε) ∧ 1 ≤ 3 * seed n ε / 10 ∧
      IsSeededExt (ext n ε) (0.9 * n) ε ∧
      ∀ r o, (univ.filter fun x => ext n ε x r = o).card * 2 ^ (3 * seed n ε / 10) = 2 ^ n

lemma CBFam.correlationBreaker {C cv : ℝ} (F : CBFam C cv) : CorrelationBreaker C cv :=
  ⟨F.d₀, fun d hd a ε h0 h1 h2 => ⟨_, F.cb d a ε, F.spec d hd a ε h0 h1 h2⟩⟩

lemma IEFam.seededExtractor {αie Cie : ℝ} (F : IEFam αie Cie) : SeededExtractor αie Cie :=
  ⟨F.n₀, fun n hn ε h0 h1 => ⟨_, F.ext n ε, F.spec n hn ε h0 h1⟩⟩

/-- A choice of the objects of (L1). -/
lemma CorrelationBreaker.fam {C cv : ℝ} (h : CorrelationBreaker C cv) : Nonempty (CBFam C cv) := by
  classical
  obtain ⟨d₀, hd⟩ := h
  have : ∀ (d a : ℕ) (ε : ℝ), ∃ (m : ℕ)
      (cb : (Fin d → Bool) → (Fin d → Bool) → (Fin a → Bool) → (Fin m → Bool)),
      d₀ ≤ d → 0 < ε → ε < 1 / 2 → C * (a + Real.logb 2 (1 / ε)) ≤ d →
        cv * d ≤ m ∧ IsStrongCB cb (0.9 * d) ε := by
    intro d a ε
    by_cases hP : d₀ ≤ d ∧ 0 < ε ∧ ε < 1 / 2 ∧ C * (a + Real.logb 2 (1 / ε)) ≤ d
    · obtain ⟨m, cb, hcb⟩ := hd d hP.1 a ε hP.2.1 hP.2.2.1 hP.2.2.2
      exact ⟨m, cb, fun _ _ _ _ => hcb⟩
    · exact ⟨0, fun _ _ _ _ => false, fun h1 h2 h3 h4 => absurd ⟨h1, h2, h3, h4⟩ hP⟩
  choose len cb hspec using this
  exact ⟨⟨d₀, len, cb, fun d hd' a ε h0 h1 h2 => hspec d a ε hd' h0 h1 h2⟩⟩

/-- A choice of the objects of (L2). -/
lemma SeededExtractor.fam {αie Cie : ℝ} (h : SeededExtractor αie Cie) :
    Nonempty (IEFam αie Cie) := by
  classical
  obtain ⟨n₀, hn⟩ := h
  have : ∀ (n : ℕ) (ε : ℝ), ∃ (d : ℕ)
      (E : (Fin n → Bool) → (Fin d → Bool) → (Fin (3 * d / 10) → Bool)),
      n₀ ≤ n → (2 : ℝ) ^ (-(αie * n)) < ε → ε < 1 →
        (d : ℝ) ≤ Cie * Real.logb 2 (n / ε) ∧ 1 ≤ 3 * d / 10 ∧ IsSeededExt E (0.9 * n) ε ∧
          ∀ r o, (univ.filter fun x => E x r = o).card * 2 ^ (3 * d / 10) = 2 ^ n := by
    intro n ε
    by_cases hP : n₀ ≤ n ∧ (2 : ℝ) ^ (-(αie * n)) < ε ∧ ε < 1
    · obtain ⟨d, E, hE⟩ := hn n hP.1 ε hP.2.1 hP.2.2
      exact ⟨d, E, fun _ _ _ => hE⟩
    · exact ⟨0, fun _ _ _ => false, fun h1 h2 h3 => absurd ⟨h1, h2, h3⟩ hP⟩
  choose seed ext hspec using this
  exact ⟨⟨n₀, seed, ext, fun n hn' ε h0 h1 => hspec n ε hn' h0 h1⟩⟩

/-- `ρ = 1/200`. -/
noncomputable def shρ : ℝ := 1 / 200
/-- `α = min(ρ/51, ρ/(6C))`, with `C` the constant of (L1). -/
noncomputable def shα (C : ℝ) : ℝ := min (shρ / 51) (shρ / (6 * C))
/-- `μ = min(cv, 1/6)`. -/
noncomputable def shμ (cv : ℝ) : ℝ := min cv (1 / 6)
/-- `β_ie = min(15 αie ρ, μ ρ/(2 Cie))`. -/
noncomputable def shCie (cv αie Cie : ℝ) : ℝ := min (15 * αie * shρ) (shμ cv * shρ / (2 * Cie))
/-- `c₀ = min(α/24, ρ/(2C), β_ie)`. -/
noncomputable def shC0 (C cv αie Cie : ℝ) : ℝ := min (shα C / 24) (min (shρ / (2 * C)) (shCie cv αie Cie))
/-- The entropy loss `δ_Li = α/3`, and the constants `c_out = β_ie/4` and `c_err = c₀/2` of
Theorem C.28. -/
noncomputable def shGamma (C : ℝ) : ℝ := shα C / 3
noncomputable def shCout (cv αie Cie : ℝ) : ℝ := shCie cv αie Cie / 4
noncomputable def shCerr (C cv αie Cie : ℝ) : ℝ := shC0 C cv αie Cie / 2
/-- The block lengths: `n₁ = ⌊αn⌋`, `r = ⌊αn/4⌋`, `n₃ = ⌊ρn⌋`, `n₄ = 30 n₃`, `n₅` the rest, the
number `D` of higher coefficients, and the advice length `a = 2n₁ + 2r`. -/
noncomputable def shN1 (C : ℝ) (n : ℕ) : ℕ := ⌊shα C * n⌋₊
noncomputable def shR (C : ℝ) (n : ℕ) : ℕ := ⌊shα C * n / 4⌋₊
noncomputable def shN3 (n : ℕ) : ℕ := ⌊shρ * n⌋₊
noncomputable def shN4 (n : ℕ) : ℕ := 30 * shN3 n
noncomputable def shN5 (C : ℝ) (n : ℕ) : ℕ := n - (shN1 C n + shN3 n + shN4 n + shR C n)
noncomputable def shDm (C : ℝ) (n : ℕ) : ℕ := (shN3 n + shN4 n + shN5 C n) / shR C n + 1
noncomputable def shA (C : ℝ) (n : ℕ) : ℕ := 2 * shN1 C n + 2 * shR C n
/-- The errors asked of (L1) and (L2): `ε_cb = 2^{-ρn/(2C)}`, `ε_ie = 2^{-β_ie n}`. -/
noncomputable def shEcb (C : ℝ) (n : ℕ) : ℝ := (2 : ℝ) ^ (-(shρ * n / (2 * C)))
noncomputable def shEie (cv αie Cie : ℝ) (n : ℕ) : ℝ := (2 : ℝ) ^ (-(shCie cv αie Cie * n))

/-- `ℓ_max = 0.3 d_ie`, the output length of `IExt`. -/
noncomputable def shLmax {cv αie Cie : ℝ} (F2 : IEFam αie Cie) (n : ℕ) : ℕ :=
  3 * F2.seed (shN4 n) (shEie cv αie Cie n) / 10

lemma shN1_split (C : ℝ) (n : ℕ) : n = shN1 C n + (n - shN1 C n) := by
  have h : shN1 C n ≤ n := by
    apply Nat.floor_le_of_le
    have h1 : shα C ≤ shρ / 51 := min_le_left _ _
    have h2 : shα C * n ≤ shρ / 51 * n := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg n)
    have h3 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    rw [shρ] at h2; linarith
  omega

/-- The input layout: the first `n₁` bits give `x₁ ∈ L` (through `eL`), the other bits give
`(x₃, x₄, x₀, x₅)` (through `eR`). -/
noncomputable def sharpInput {L K : Type} (C : ℝ) (n : ℕ) (eL : Bits (shN1 C n) ≃ L)
    (eR : Bits (n - shN1 C n) ≃ Bits (shN3 n) × Bits (shN4 n) × K × Bits (shN5 C n)) :
    Bits n ≃ Inp L (Bits (shN3 n)) (Bits (shN4 n)) K (Bits (shN5 C n)) :=
  (splitBits (shN1 C n) (n - shN1 C n) (shN1_split C n)).trans (Equiv.prodCongr eL eR)

/-- **The extractor `Ext` of Definition C.27 on `{0,1}^n`, with output length `l`**, as a formula
in the objects `F1` (L1) and `F2` (L2) and in the encodings `π, ι₂, eA, eL, eR`:
`x, y ↦ IExt_l(y₄, prefix(AdvCB(x₃, y₃, eA(x₁, y₁, p_x(z), p_y(z)))))`, `z = π(x₁ y₁)`,
with `AdvCB = F1.cb n₃ a ε_cb` and `IExt = F2.ext n₄ ε_ie`. -/
noncomputable def sharpExt {C cv αie Cie : ℝ} (F1 : CBFam C cv) (F2 : IEFam αie Cie) (n : ℕ)
    {L K : Type} [Field L] [Fintype L] [DecidableEq L] [Field K] [Fintype K] [DecidableEq K]
    (π : L →+ K) (ι2 : Bits (shN3 n) × Bits (shN4 n) × Bits (shN5 C n) → Fin (shDm C n) → K)
    (eA : L × L × K × K ≃ Bits (shA C n)) (eL : Bits (shN1 C n) ≃ L)
    (eR : Bits (n - shN1 C n) ≃ Bits (shN3 n) × Bits (shN4 n) × K × Bits (shN5 C n)) (l : ℕ) :
    Bits n → Bits n → Bits l :=
  fun x y => extT π ι2 eA (F1.cb (shN3 n) (shA C n) (shEcb C n))
    (truncE (F2.ext (shN4 n) (shEie cv αie Cie n)) l) prefixBits (sharpInput C n eL eR x)
    (sharpInput C n eL eR y)

/-- The map `Φ` of Definition C.27, in the same encodings. -/
noncomputable def sharpPhi (C : ℝ) (n : ℕ)
    {L K : Type} [Field L] [Field K]
    (π : L →+ K) (ι2 : Bits (shN3 n) × Bits (shN4 n) × Bits (shN5 C n) → Fin (shDm C n) → K)
    (eL : Bits (shN1 C n) ≃ L)
    (eR : Bits (n - shN1 C n) ≃ Bits (shN3 n) × Bits (shN4 n) × K × Bits (shN5 C n))
    (x y : Bits n) : (L × K × Bits (shN3 n)) × (L × K × Bits (shN3 n)) :=
  PhiT π ι2 (sharpInput C n eL eR x) (sharpInput C n eL eR y)

set_option maxHeartbeats 4000000 in
/-- **Theorem C.28** (i), (ii), without the running times, for **every** choice of the fields
`L ≅ 𝔽_{2^{n₁}}`, `K ≅ 𝔽_{2^r}`, of the additive surjection `π`, of the injection `ι₂` and of the
bijections `eA, eL, eR`. `PaperLayout.lean` contains the choice of Definition C.27. (The block `x₅`
of the paper contains the free coefficient `u^{(0)}`, and here `n₅` counts only its other bits.) -/
theorem sharp_family {C cv αie Cie : ℝ} (hC : 1 < C) (hcv : 0 < cv) (hai0 : 0 < αie)
    (hai1 : αie < 1) (hCie : 0 < Cie) (d0 n0' : ℕ) :
    ∃ N0 : ℕ, ∀ (F1 : CBFam C cv) (F2 : IEFam αie Cie), F1.d₀ ≤ d0 → F2.n₀ ≤ n0' →
    ∀ n : ℕ, N0 ≤ n → shCout cv αie Cie * n ≤ shLmax (cv := cv) F2 n ∧
    ∀ l : ℕ, l ≤ shLmax (cv := cv) F2 n →
    ∀ (L K : Type) [Field L] [Fintype L] [DecidableEq L] [Field K] [Fintype K] [DecidableEq K],
    Fintype.card L = 2 ^ shN1 C n → Fintype.card K = 2 ^ shR C n →
    ∀ π : L →+ K, Function.Surjective π →
    ∀ ι2 : Bits (shN3 n) × Bits (shN4 n) × Bits (shN5 C n) → Fin (shDm C n) → K,
    Function.Injective ι2 →
    ∀ (eA : L × L × K × K ≃ Bits (shA C n)) (eL : Bits (shN1 C n) ≃ L)
      (eR : Bits (n - shN1 C n) ≃ Bits (shN3 n) × Bits (shN4 n) × K × Bits (shN5 C n)),
    IsNMExt (sharpExt F1 F2 n π ι2 eA eL eR l) ((1 - shGamma C) * n)
        ((2 : ℝ) ^ (-(shCerr C cv αie Cie * n))) ∧
      ∀ (φ : (L × K × Bits (shN3 n)) × (L × K × Bits (shN3 n))) (w : Bits l),
        (univ.filter fun p : Bits n × Bits n => sharpPhi C n π ι2 eL eR p.1 p.2 = φ ∧
        sharpExt F1 F2 n π ι2 eA eL eR l p.1 p.2 = w).card * 2 ^ l =
          2 ^ (2 * shN4 n + 2 * shN5 C n) := by
  classical
  set ρ : ℝ := shρ with hρdef
  have hρ : ρ = 1 / 200 := rfl
  have hρ0 : 0 < ρ := by rw [hρ]; norm_num
  have hC0 : 0 < C := by linarith
  set α : ℝ := shα C with hαdef
  have hαd : α = min (ρ / 51) (ρ / (6 * C)) := rfl
  have hα0 : 0 < α := by rw [hαd]; exact lt_min (by positivity) (by positivity)
  have hαρ : α ≤ ρ / 51 := by rw [hαd]; exact min_le_left _ _
  have hαC : α ≤ ρ / (6 * C) := by rw [hαd]; exact min_le_right _ _
  set μ : ℝ := shμ cv with hμdef
  have hμd : μ = min cv (1 / 6) := rfl
  have hμ0 : 0 < μ := by rw [hμd]; exact lt_min hcv (by norm_num)
  have hμcv : μ ≤ cv := by rw [hμd]; exact min_le_left _ _
  have hμ6 : μ ≤ 1 / 6 := by rw [hμd]; exact min_le_right _ _
  set cie : ℝ := shCie cv αie Cie with hciedef
  have hcied : cie = min (15 * αie * ρ) (μ * ρ / (2 * Cie)) := rfl
  have hcie0 : 0 < cie := by rw [hcied]; exact lt_min (by positivity) (by positivity)
  have hcie1 : cie ≤ 15 * αie * ρ := by rw [hcied]; exact min_le_left _ _
  have hcie2 : cie ≤ μ * ρ / (2 * Cie) := by rw [hcied]; exact min_le_right _ _
  set c0 : ℝ := shC0 C cv αie Cie with hc0def
  have hc0d : c0 = min (α / 24) (min (ρ / (2 * C)) cie) := rfl
  have hc00 : 0 < c0 := by
    rw [hc0d]; exact lt_min (by positivity) (lt_min (by positivity) hcie0)
  have hc0α : c0 ≤ α / 24 := by rw [hc0d]; exact min_le_left _ _
  have hc0C : c0 ≤ ρ / (2 * C) := by rw [hc0d]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hc0e : c0 ≤ cie := by rw [hc0d]; exact (min_le_right _ _).trans (min_le_right _ _)
  have hev := (ev_lin 32 α hα0).and ((ev_lin ((d0 : ℝ) + 1) ρ hρ0).and
    ((ev_lin ((n0' : ℝ) + 1) ρ hρ0).and ((ev_log Cie (μ * ρ / 4) hCie (by positivity)).and
    ((ev_lin 64 cie hcie0).and (ev_exp 14 (c0 / 2) (by positivity))))))
  obtain ⟨N0, hN0⟩ := eventually_atTop.1 hev
  refine ⟨N0, fun F1 F2 hdF hnF n hn => ?_⟩
  obtain ⟨A1, A2, A3, A4, A5, A6⟩ := hN0 n hn
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hαρn : α * n ≤ ρ / 51 * n := mul_le_mul_of_nonneg_right hαρ hn0
  have hρn : (32 * 51 : ℝ) ≤ ρ * n := by linarith
  have hnpos : (0 : ℝ) < n := by
    rcases hn0.lt_or_eq with h | h
    · exact h
    · rw [← h, mul_zero] at hρn; norm_num at hρn
  -- the block lengths
  set n1 := shN1 C n with hn1d
  set r := shR C n with hrd
  set n3 := shN3 n with hn3d
  set n4 := shN4 n with hn4d'
  have hn4d : n4 = 30 * n3 := rfl
  have fn1 : (n1 : ℝ) ≤ α * n := Nat.floor_le (by positivity)
  have fn1' : α * n - 1 ≤ n1 := by
    have h : α * n < (n1 : ℝ) + 1 := Nat.lt_floor_add_one (α * n); linarith
  have fr : (r : ℝ) ≤ α * n / 4 := Nat.floor_le (by positivity)
  have fr' : α * n / 4 - 1 ≤ r := by
    have h : α * n / 4 < (r : ℝ) + 1 := Nat.lt_floor_add_one (α * n / 4); linarith
  have fn3 : (n3 : ℝ) ≤ ρ * n := Nat.floor_le (by positivity)
  have fn3' : ρ * n - 1 ≤ n3 := by
    have h : ρ * n < (n3 : ℝ) + 1 := Nat.lt_floor_add_one (ρ * n); linarith
  have hsum : n1 + n3 + n4 + r ≤ n := by
    have : ((n1 + n3 + n4 + r : ℕ) : ℝ) ≤ n := by
      push_cast [hn4d]
      rw [hρ] at fn3 hαρn
      linarith
    exact_mod_cast this
  set n5 := shN5 C n with hn5d'
  have hn5d : n5 = n - (n1 + n3 + n4 + r) := rfl
  have hn_eq : n1 + n3 + n4 + r + n5 = n := by omega
  have hr1 : 1 ≤ r := by
    have : (1 : ℝ) ≤ r := by linarith
    exact_mod_cast this
  have hrn1 : r ≤ n1 := Nat.floor_le_floor (by linarith)
  have hn1ne : n1 ≠ 0 := by omega
  have hrne : r ≠ 0 := by omega
  set Dm := shDm C n with hDmd'
  have hDmd : Dm = (n3 + n4 + n5) / r + 1 := rfl
  have hDm : n3 + n4 + n5 ≤ r * Dm := (Nat.lt_mul_div_succ _ (by omega)).le
  have hDm' : Dm ≤ n + 1 := by
    have := Nat.div_le_self (n3 + n4 + n5) r; omega
  -- the fields
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set a := shA C n with had'
  have had : a = 2 * n1 + 2 * r := rfl
  -- the correlation breaker
  set εcb : ℝ := shEcb C n with hεcbd'
  have hεcbd : εcb = (2 : ℝ) ^ (-(ρ * n / (2 * C))) := rfl
  have hεcb0 : 0 < εcb := by rw [hεcbd]; positivity
  have hlogcb : Real.logb 2 (1 / εcb) = ρ * n / (2 * C) := by
    rw [hεcbd, one_div, ← Real.rpow_neg (by norm_num), neg_neg, Real.logb_rpow (by norm_num)
      (by norm_num)]
  have hαC' : α * (6 * C) ≤ ρ := by rwa [le_div_iff₀ (by positivity)] at hαC
  have hαCn : α * (6 * C) * n ≤ ρ * n := mul_le_mul_of_nonneg_right hαC' hn0
  have hρC : 3 * α * n ≤ ρ * n / (2 * C) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  have hεcb1 : εcb < 1 / 2 := by
    rw [hεcbd, show (1 : ℝ) / 2 = 2 ^ (-1 : ℝ) by norm_num]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
  have hcbcond : C * ((a : ℝ) + Real.logb 2 (1 / εcb)) ≤ n3 := by
    rw [hlogcb]
    have h1 : C * (a : ℝ) ≤ 5 / 12 * (ρ * n) := by
      have e1 : C * (n1 : ℝ) ≤ C * (α * n) := mul_le_mul_of_nonneg_left fn1 hC0.le
      have e2 : C * (r : ℝ) ≤ C * (α * n / 4) := mul_le_mul_of_nonneg_left fr hC0.le
      push_cast [had]; linarith
    have h2 : C * (ρ * n / (2 * C)) = ρ * n / 2 := by field_simp
    rw [mul_add, h2]; linarith
  have hd0 : d0 ≤ n3 := by
    have : (d0 : ℝ) ≤ n3 := by linarith
    exact_mod_cast this
  obtain ⟨hm, hcb⟩ := F1.spec n3 (hdF.trans hd0) a εcb hεcb0 hεcb1 hcbcond
  set m := F1.len n3 a εcb with hmdef
  set cb := F1.cb n3 a εcb with hcbdef
  -- the seeded extractor
  set εie : ℝ := shEie cv αie Cie n with hεied'
  have hεied : εie = (2 : ℝ) ^ (-(cie * n)) := rfl
  have hεie0 : 0 < εie := by rw [hεied]; positivity
  have hn0' : n0' ≤ n4 := by
    have : (n0' : ℝ) ≤ n3 := by linarith
    have : n0' ≤ n3 := by exact_mod_cast this
    omega
  have hn4r : (n4 : ℝ) = 30 * n3 := by push_cast [hn4d]; ring
  have hεie1 : (2 : ℝ) ^ (-(αie * n4)) < εie := by
    apply Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
    rw [hn4r]
    have e1 : cie * n ≤ 15 * αie * ρ * n := mul_le_mul_of_nonneg_right hcie1 hn0
    have e2 : αie * (ρ * n - 1) ≤ αie * n3 := mul_le_mul_of_nonneg_left fn3' hai0.le
    have e3 : 0 < αie * (ρ * n - 2) := mul_pos hai0 (by linarith)
    linarith
  have hεie2 : εie < 1 := by
    have : 0 < cie * n := mul_pos hcie0 hnpos
    rw [hεied]; exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  obtain ⟨hdd, hℓ1, hEe, hEf⟩ := F2.spec n4 (hnF.trans hn0') εie hεie1 hεie2
  set dd := F2.seed n4 εie with hdddef
  set E := F2.ext n4 εie with hEdef
  -- the seed length
  have hn4pos : (0 : ℝ) < n4 := by rw [hn4r]; linarith
  have hn4n : (n4 : ℝ) ≤ n := by
    have : n4 ≤ n := by omega
    exact_mod_cast this
  have hddup : (dd : ℝ) ≤ 3 / 4 * (μ * ρ * n) := by
    have hl : Real.logb 2 (n4 / εie) = Real.logb 2 n4 + cie * n := by
      rw [Real.logb_div hn4pos.ne' hεie0.ne', hεied, Real.logb_rpow (by norm_num) (by norm_num)]
      ring
    have hl2 : Real.logb 2 n4 ≤ Real.logb 2 n := Real.logb_le_logb_of_le (by norm_num) hn4pos hn4n
    have hc : Cie * cie ≤ μ * ρ / 2 := by
      have := mul_le_mul_of_nonneg_left hcie2 hCie.le
      rwa [show Cie * (μ * ρ / (2 * Cie)) = μ * ρ / 2 by field_simp] at this
    rw [hl] at hdd
    have e1 : Cie * Real.logb 2 n4 ≤ Cie * Real.logb 2 n := mul_le_mul_of_nonneg_left hl2 hCie.le
    have e2 : Cie * cie * n ≤ μ * ρ / 2 * n := mul_le_mul_of_nonneg_right hc hn0
    have e3 : Cie * (Real.logb 2 n4 + cie * n) = Cie * Real.logb 2 n4 + Cie * cie * n := by ring
    linarith
  have hdm : dd ≤ m := by
    have e1 : μ * (n3 : ℝ) ≤ cv * n3 := mul_le_mul_of_nonneg_right hμcv (Nat.cast_nonneg _)
    have e2 : μ * (ρ * n - 1) ≤ μ * n3 := mul_le_mul_of_nonneg_left fn3' hμ0.le
    have e3 : 0 ≤ μ * (ρ * n / 4 - 1) := mul_nonneg hμ0.le (by linarith)
    have : (dd : ℝ) ≤ m := by linarith
    exact_mod_cast this
  have hℓr : ((3 * dd / 10 : ℕ) : ℝ) * 10 ≤ 3 * dd := by
    have : (3 * dd / 10) * 10 ≤ 3 * dd := Nat.div_mul_le_self _ _
    exact_mod_cast this
  have hℓr' : 3 * (dd : ℝ) ≤ ((3 * dd / 10 : ℕ) : ℝ) * 10 + 9 := by
    have : 3 * dd ≤ (3 * dd / 10) * 10 + 9 := by omega
    exact_mod_cast this
  have hℓup : ((3 * dd / 10 : ℕ) : ℝ) ≤ ρ * n / 20 := by
    have e1 : μ * (ρ * n) ≤ 1 / 6 * (ρ * n) := mul_le_mul_of_nonneg_right hμ6 (by linarith)
    linarith
  obtain ⟨f, hf⟩ := bit_balanced hℓ1
  have hlb := seed_lb hEe f hf (by
    rw [card_bits, show (2 : ℝ) ^ (0.9 * (n4 : ℝ)) * 2 = 2 ^ (0.9 * (n4 : ℝ) + 1) by
      rw [← rpow_mul_rpow, Real.rpow_one]]
    push_cast
    rw [← Real.rpow_natCast]
    apply two_rpow_le
    rw [hn4r]; linarith)
  have hddlow : cie * n - 1 ≤ dd := by
    rw [card_bits] at hlb
    have : (1 : ℝ) / (2 * ((2 ^ dd : ℕ) : ℝ)) = 2 ^ (-(dd : ℝ) - 1) := by
      push_cast
      rw [show -(dd : ℝ) - 1 = -((dd : ℝ) + 1) by ring, Real.rpow_neg (by norm_num),
        Real.rpow_add (by norm_num), Real.rpow_natCast, Real.rpow_one, one_div, mul_comm]
    rw [this, hεied, Real.rpow_le_rpow_left_iff (by norm_num)] at hlb
    linarith
  have hLm : shLmax (cv := cv) F2 n = 3 * dd / 10 := rfl
  refine ⟨?_, ?_⟩
  · rw [hLm]; change cie / 4 * n ≤ _; linarith
  intro l hlℓ L K _ _ _ _ _ _ hcardL hcardK π hπ ι2 hι2 eA eL eR
  rw [hLm] at hlℓ
  replace hcardL : Fintype.card L = 2 ^ n1 := hcardL
  replace hcardK : Fintype.card K = 2 ^ r := hcardK
  have hcardA : Fintype.card (L × L × K ×
      K) = 2 ^ a := by
    simp only [Fintype.card_prod, hcardL, hcardK, had]; ring
  have hℓup' : (l : ℝ) ≤ ρ * n / 20 := le_trans (by exact_mod_cast hlℓ) hℓup
  -- the prefix
  have hmd : m = dd + (m - dd) := by omega
  let pre : Bits m → Bits dd := fun v => (splitBits dd (m - dd) hmd v).1
  have hpre : ∀ r', (univ.filter fun v => pre v = r').card * Fintype.card (Bits dd) =
      Fintype.card (Bits m) := fun r' => by
    rw [card_bits, card_bits]; exact card_trunc_fiber hmd r'
  -- the input
  have hnn1 : n = n1 + (n - n1) := shN1_split C n
  let e := sharpInput C n eL eR
  have he : e = (splitBits n1 (n - n1) hnn1).trans (Equiv.prodCongr eL eR) := rfl
  -- `IExt_l`
  set El := truncE E l with hEld
  have hElf : ∀ r' o, (univ.filter fun b => El b r' = o).card * Fintype.card (Bits l) =
      Fintype.card (Bits n4) := fun r' o => by
    rw [card_bits l]
    exact truncE_fiber hlℓ (fun r o => by rw [card_bits]; exact hEf r o) r' o
  have hEle : IsSeededExt El (0.9 * n4) εie :=
    hEe.comp_trunc (fun o => (prefixBits o : Bits l)) (fun o' => by
      rw [card_bits, card_bits]; exact card_prefix_fiber hlℓ o') (by rw [card_bits]; positivity)
  have hpre_eq : (fun v => (prefixBits v : Bits dd)) = pre := funext fun v => prefixBits_eq hmd v
  have hExt : sharpExt F1 F2 n π ι2 eA eL eR l =
      fun x y => extT π ι2 eA cb El pre (e x) (e y) := by
    rw [← hpre_eq]; rfl
  rw [hExt]
  refine ⟨IsNMExt.comp_equiv (Ext := extT π ι2 eA cb El pre) ?_ e, fun φ w => ?_⟩
  · rw [isNMExt_iff]
    intro X Y hX hY g h hgh
    obtain ⟨k, hkd⟩ : ∃ k : ℝ, k = (1 - shGamma C) * n := ⟨_, rfl⟩
    rw [← hkd] at hX hY
    replace hkd : k = (1 - α / 3) * n := hkd
    have hnr : ((n : ℕ) : ℝ) = n1 + n3 + n4 + r + n5 := by exact_mod_cast hn_eq.symm
    have c1 : (Fintype.card (Bits n3 × Bits n4 × K × Bits n5) : ℝ) =
        2 ^ ((n : ℝ) - n1) := by
      simp only [Fintype.card_prod, card_bits, hcardK]
      rw [← pow_add, ← pow_add, ← pow_add, cast_two_pow]; congr 1; push_cast; linarith
    have c3 : (Fintype.card (L × Bits n4 × K × Bits n5) : ℝ) =
        2 ^ ((n : ℝ) - n3) := by
      simp only [Fintype.card_prod, card_bits, hcardK, hcardL]
      rw [← pow_add, ← pow_add, ← pow_add, cast_two_pow]; congr 1; push_cast; linarith
    have c4 : (Fintype.card (L × Bits n3 × K × Bits n5) : ℝ) =
        2 ^ ((n : ℝ) - 30 * n3) := by
      simp only [Fintype.card_prod, card_bits, hcardK, hcardL]
      rw [← pow_add, ← pow_add, ← pow_add, cast_two_pow]; congr 1; push_cast; linarith
    set s := (2 : ℝ) ^ ((n : ℝ) - n1) * 2 ^ (-k) with hsd
    have hs : ∀ l', (∑ x, if x.1 = l' then X.prob x else 0) ≤ s := fun l' => by
      have := marg_le (Equiv.refl _) X.prob hX l'; rwa [c1] at this
    have ht : ∀ l', (∑ y, if y.1 = l' then Y.prob y else 0) ≤ s := fun l' => by
      have := marg_le (Equiv.refl _) Y.prob hY l'; rwa [c1] at this
    let φ3 : Inp (L) (Bits n3) (Bits n4) (K) (Bits n5) ≃
        Bits n3 × (L × Bits n4 × K × Bits n5) :=
      { toFun := fun x => (x.2.1, (x.1, x.2.2)), invFun := fun v => (v.2.1, v.1, v.2.2),
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    -- the fibres of the projections to the blocks `x₃` and `x₄`
    have fib : ∀ {β γ' : Type} [Fintype β] [DecidableEq β] [Fintype γ']
        (φ : Inp L (Bits n3) (Bits n4) K (Bits n5) ≃ β × γ') (b : β),
        ((univ.filter fun x => (φ x).1 = b).card : ℝ) ≤ Fintype.card γ' := fun φ b => by
      have := marg_le φ (fun _ => (1 : ℝ)) (M := 1) (fun _ => le_rfl) b
      rwa [mul_one, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one] at this
    have hc3 : ∀ b, ((univ.filter fun x : Inp L (Bits n3) (Bits n4) K (Bits n5) =>
        x.2.1 = b).card : ℝ) ≤ 2 ^ ((n : ℝ) - n3) := fun b => by
      have := fib φ3 b; rwa [c3] at this
    have hc4 : ∀ b, ((univ.filter fun x : Inp L (Bits n3) (Bits n4) K (Bits n5) =>
        x.2.2.1 = b).card : ℝ) ≤ 2 ^ ((n : ℝ) - 30 * n3) := fun b => by
      have := fib frontB4 b; rwa [c4] at this
    -- `ε_H = 2^{-ρn/100}`
    set εH := (2 : ℝ) ^ (-(ρ * n / 100)) with hεHd
    have hεH0 : 0 < εH := by positivity
    have hlogH : Real.logb 2 (1 / εH) = ρ * n / 100 := by
      rw [hεHd, one_div, ← Real.rpow_neg (by norm_num), neg_neg, Real.logb_rpow (by norm_num)
        (by norm_num)]
    have hcO : (Fintype.card (Bits l) : ℝ) ≤ 2 ^ (l : ℝ) := by rw [card_bits, cast_two_pow]
    have hcB3 : (Fintype.card (Bits n3 × Bits n3) : ℝ) ≤ 2 ^ (2 * (n3 : ℝ)) := by
      rw [Fintype.card_prod, card_bits, ← pow_add, cast_two_pow]
      apply two_rpow_le; push_cast; linarith
    have hcN : (Fintype.card (L × L × K × K) : ℝ) ≤ 2 ^ (2 * (n1 : ℝ) + 2 * r) := by
      rw [hcardA, cast_two_pow]; apply two_rpow_le; push_cast [had]; exact le_rfl
    -- the min-entropy of `X₃`, `Y₃` given `A` (Step 2), and of `Y₄` given `J` (Step 4)
    have hk3 : 0.9 * (n3 : ℝ) ≤ k - (2 * (n1 : ℝ) + 2 * r) - Real.logb 2 (1 / εH) -
        ((n : ℝ) - n3) := by
      rw [hlogH, hkd]; linarith
    have hk4 : 0.9 * (n4 : ℝ) ≤ k - (2 * (n1 : ℝ) + 2 * r) - Real.logb 2 (1 / εH) -
        2 * (n3 : ℝ) - Real.logb 2 (1 / εH) - l - Real.logb 2 (1 / εH) - ((n : ℝ) - 30 * n3) := by
      rw [hlogH, hkd, hn4r]; linarith
    set B := (2 : ℝ) ^ (((r : ℝ) + n1) / 2) * s with hBd
    have hBst : (Fintype.card (K) : ℝ) * Fintype.card (L) * s * s ≤
        B ^ 2 := by
      rw [hcardK, hcardL, cast_two_pow, cast_two_pow, hBd, mul_pow, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num), rpow_mul_rpow]
      apply le_of_eq; push_cast; ring_nf
    have key := extT_nm π hπ hι2 eA.injective hcb hEle hpre hεcb0.le hεie0.le hεH0
      (by positivity) X Y hX hY hs ht hBst hc3 hc4 hcN hcB3 hcO hk3 hk4 g h hgh
    refine le_trans (mul_le_mul_of_nonneg_left key (by norm_num)) ?_
    have hcK : (Fintype.card (K) : ℝ) = 2 ^ (r : ℝ) := by
      rw [hcardK, cast_two_pow]
    exact error_arith (n := n) (n1 := n1) (r := r) (Dm := Dm) hρ hn0 hα0 hαρ hc0α hc0C hc0e
      fn1' fr' fr (Nat.cast_nonneg _) (by exact_mod_cast hDm') A6 (by rw [hsd, hkd]) hBd hεcbd hεied
      hεHd hcK
  · have h1 := extT_count π ι2 eA cb El pre hElf φ w
    rw [card_bits, card_bits, card_bits] at h1
    rw [show 2 ^ (2 * shN4 n + 2 * shN5 C n) = (2 ^ n4) ^ 2 * (2 ^ n5) ^ 2 by
      rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1; ring, ← h1]
    congr 1
    simp only [Finset.card_filter]
    exact Fintype.sum_equiv (e.prodCongr e) _ _ fun xy => rfl

lemma shα_pos {C : ℝ} (hC : 0 < C) : 0 < shα C :=
  lt_min (by unfold shρ; norm_num) (by unfold shρ; positivity)

lemma shα_le (C : ℝ) : shα C ≤ 1 / 200 / 51 := min_le_left _ _

lemma shCie_pos {cv αie Cie : ℝ} (hcv : 0 < cv) (hai0 : 0 < αie) (hCie : 0 < Cie) :
    0 < shCie cv αie Cie := by
  have hμ : 0 < shμ cv := lt_min hcv (by norm_num)
  exact lt_min (by unfold shρ; positivity) (by unfold shρ; positivity)

lemma shGamma_pos {C : ℝ} (hC : 0 < C) : 0 < shGamma C := by
  have := shα_pos hC; unfold shGamma; positivity

lemma shGamma_lt_one (C : ℝ) : shGamma C < 1 := by
  have := shα_le C; unfold shGamma; linarith

lemma shCout_pos {cv αie Cie : ℝ} (hcv : 0 < cv) (hai0 : 0 < αie) (hCie : 0 < Cie) :
    0 < shCout cv αie Cie := by
  have := shCie_pos hcv hai0 hCie; unfold shCout; positivity

lemma shCerr_pos {C cv αie Cie : ℝ} (hC : 0 < C) (hcv : 0 < cv) (hai0 : 0 < αie)
    (hCie : 0 < Cie) : 0 < shCerr C cv αie Cie := by
  have h1 := shα_pos hC
  have h2 := shCie_pos hcv hai0 hCie
  unfold shCerr shC0
  have : 0 < min (shα C / 24) (min (shρ / (2 * C)) (shCie cv αie Cie)) :=
    lt_min (by positivity) (lt_min (by unfold shρ; positivity) h2)
  positivity

end Explicit

end Cnmc
