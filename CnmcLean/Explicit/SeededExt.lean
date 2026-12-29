/-
# The seeded extractor (L2), proved (Appendix C.7.1)

The statement is that of [Li17, Theorem 7.5], but the extractor is a different and simpler one. Let
`K = 𝔽_{2^b}` with `b = ⌈5 log(n/ε)⌉`. The seed is a pair `(u, v)` of elements of `K`, and

  `E(x, (u, v))` = the first `⌊3·2b/10⌋` bits of `(x₀ + ∑_i x_i u^{i+1})·v`,

where `x₀ ∈ K` is given by the first `b` bits of `x`, the `x_i ∈ {0,1}` are the other bits, and `v`
is replaced by `1` if `v = 0`. For `x ≠ x'` the two values are different except for at most `n`
elements `u`, so `E` is an almost universal family of hash functions, and the leftover hash lemma
applies. For a fixed seed, `E` is linear over `𝔽₂` and `x₀` makes all fibres equal.
-/
import CnmcLean.Explicit.ExtParams
import CnmcLean.Explicit.PaperLayout
import CnmcLean.Explicit.Explicit43

open Finset Filter

namespace Cnmc

namespace Explicit

section LHL

variable {B R O : Type*} [Fintype B] [DecidableEq B] [Fintype R] [Nonempty R] [Fintype O]
  [DecidableEq O] [Nonempty O]

/-- The leftover hash lemma for an almost universal family. -/
lemma isSeededExt_of_collision {E : B → R → O} {k ε c : ℝ} (hc0 : 0 ≤ c) (hε : 0 ≤ ε)
    (hc : ∀ x x', x ≠ x' → ((univ.filter fun r => E x r = E x' r).card : ℝ) ≤
      Fintype.card R * (1 / Fintype.card O + c))
    (hk : (Fintype.card O : ℝ) * ((2 : ℝ) ^ (-k) + c) ≤ (2 * ε) ^ 2) : IsSeededExt E k ε := by
  intro X hX
  set N : ℝ := (Fintype.card R : ℝ) with hN
  set M : ℝ := (Fintype.card O : ℝ) with hM
  have hN0 : 0 < N := by rw [hN]; exact_mod_cast Fintype.card_pos
  have hM0 : 0 < M := by rw [hM]; exact_mod_cast Fintype.card_pos
  set a : R → O → ℝ := fun r o => ∑ x, if E x r = o then X.prob x * (1 / N) else 0 with ha
  have hsum : ∑ r, ∑ o, a r o = 1 := by
    have : ∀ r, ∑ o, a r o = 1 / N := by
      intro r
      simp only [ha]
      rw [Finset.sum_comm]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      rw [← Finset.sum_mul, X.sum_one, one_mul]
    simp only [this]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div_cancel hN0.ne']
  have hsq : ∑ r, ∑ o, a r o ^ 2 ≤ 1 / N * (2 ^ (-k) + (1 / M + c)) := by
    have e1 : ∑ r, ∑ o, a r o ^ 2 = ∑ x, ∑ x', X.prob x * X.prob x' * (1 / N) ^ 2 *
        ((univ.filter fun r => E x r = E x' r).card : ℝ) := by
      have : ∀ r, ∑ o, a r o ^ 2 = ∑ x, ∑ x', if E x r = E x' r then
          X.prob x * X.prob x' * (1 / N) ^ 2 else 0 := by
        intro r
        simp only [ha, sq (∑ x, _), Finset.sum_mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x' _ => ?_
        rw [Finset.sum_eq_single (E x r)]
        · by_cases h : E x r = E x' r
          · simp only [h, ite_true]; ring
          · rw [ite_eq_right h, ite_eq_right (Ne.symm h), mul_zero]
        · intro o _ ho; rw [ite_eq_right (Ne.symm ho), zero_mul]
        · simp
      simp only [this]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x' _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [e1]
    have h1 : ∀ x x', X.prob x * X.prob x' * (1 / N) ^ 2 *
        ((univ.filter fun r => E x r = E x' r).card : ℝ) ≤
        (if x = x' then X.prob x * (2 ^ (-k) * (1 / N)) else 0) +
          X.prob x * X.prob x' * (1 / N * (1 / M + c)) := by
      intro x x'
      have p1 := X.nonneg x
      have p2 := X.nonneg x'
      by_cases h : x = x'
      · subst h
        simp only [ite_true, Finset.filter_true, Finset.card_univ]
        have e : X.prob x * X.prob x * (1 / N) ^ 2 * (Fintype.card R : ℝ) =
            X.prob x * (X.prob x * (1 / N)) := by rw [← hN]; field_simp
        rw [e]
        have : X.prob x * (X.prob x * (1 / N)) ≤ X.prob x * (2 ^ (-k) * (1 / N)) := by
          gcongr; exact hX x
        have : 0 ≤ X.prob x * X.prob x * (1 / N * (1 / M + c)) := by positivity
        linarith
      · rw [ite_eq_right h, zero_add]
        calc _ ≤ X.prob x * X.prob x' * (1 / N) ^ 2 * (N * (1 / M + c)) := by
              gcongr; exact hc x x' h
          _ = _ := by field_simp
    refine (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun x' _ => h1 x x').trans (le_of_eq ?_)
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [← Finset.sum_mul, X.sum_one]
    simp only [← Finset.sum_mul, ← Finset.mul_sum, X.sum_one]
    ring
  set S := ∑ r, ∑ o, |a r o - 1 / M * (1 / N)| with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hSsq : S ^ 2 ≤ M * ((2 : ℝ) ^ (-k) + c) := by
    have h1 : S = ∑ z : R × O, |a z.1 z.2 - 1 / M * (1 / N)| := by
      rw [Fintype.sum_prod_type]
    have h2 := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (R × O)))
      (f := fun z => |a z.1 z.2 - 1 / M * (1 / N)|)
    rw [← h1, Finset.card_univ, Fintype.card_prod, Fintype.sum_prod_type] at h2
    simp only [sq_abs] at h2
    have h3 : ∑ r, ∑ o, (a r o - 1 / M * (1 / N)) ^ 2 =
        ∑ r, ∑ o, a r o ^ 2 - 1 / (M * N) := by
      have : ∀ r o, (a r o - 1 / M * (1 / N)) ^ 2 =
          a r o ^ 2 - 2 * (1 / M * (1 / N)) * a r o + (1 / M * (1 / N)) ^ 2 := fun r o => by ring
      simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hN, ← hM]
      field_simp; ring
    rw [h3] at h2
    push_cast at h2
    rw [← hN, ← hM] at h2
    calc S ^ 2 ≤ N * M * (∑ r, ∑ o, a r o ^ 2 - 1 / (M * N)) := h2
      _ ≤ N * M * (1 / N * (2 ^ (-k) + (1 / M + c)) - 1 / (M * N)) := by gcongr
      _ = _ := by field_simp; ring
  have : S ≤ 2 * ε := abs_le_of_sq_le_sq' (hSsq.trans hk) (by positivity) |>.2
  linarith

end LHL

section Hash

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

/-- `∑_i x_i u^{i+1}`, where the bits `x_i` are read as elements `0, 1` of `K`. -/
noncomputable def bitPoly {m : ℕ} (x : Bits m) : Polynomial K :=
  ∑ i : Fin m, Polynomial.monomial (i.val + 1) (if x i then (1 : K) else 0)

omit [Fintype K] [DecidableEq K] in
lemma coeff_bitPoly {m : ℕ} (x : Bits m) (i : Fin m) :
    (bitPoly x : Polynomial K).coeff (i.val + 1) = if x i then 1 else 0 := by
  rw [bitPoly, Polynomial.finsetSum_coeff, Finset.sum_eq_single i]
  · rw [Polynomial.coeff_monomial_same]
  · intro j _ hj
    exact Polynomial.coeff_monomial_of_ne _ fun h => hj (Fin.ext (by omega))
  · simp

omit [Fintype K] [DecidableEq K] in
lemma coeff_zero_bitPoly {m : ℕ} (x : Bits m) : (bitPoly x : Polynomial K).coeff 0 = 0 := by
  rw [bitPoly, Polynomial.finsetSum_coeff]
  exact Finset.sum_eq_zero fun i _ => Polynomial.coeff_monomial_of_ne _ (by omega)

omit [Fintype K] [DecidableEq K] in
lemma natDegree_bitPoly {m : ℕ} (x : Bits m) : (bitPoly x : Polynomial K).natDegree ≤ m :=
  Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ =>
    (Polynomial.natDegree_monomial_le _).trans (by omega)

/-- The hash value `x₀ + ∑_i x_i u^{i+1}`. -/
noncomputable def hashK {m : ℕ} (x : K × Bits m) (u : K) : K := x.1 + (bitPoly x.2).eval u

/-- Two different inputs have the same hash value for at most `m` elements `u`. -/
lemma card_hash_eq {m : ℕ} {x x' : K × Bits m} (h : x ≠ x') :
    (univ.filter fun u => hashK x u = hashK x' u).card ≤ m := by
  set p : Polynomial K := Polynomial.C (x.1 - x'.1) + (bitPoly x.2 - bitPoly x'.2) with hp
  have hp0 : p ≠ 0 := by
    intro h0
    refine h (Prod.ext ?_ (funext fun i => ?_))
    · have := congrArg (fun q : Polynomial K => q.coeff 0) h0
      simpa [hp, coeff_zero_bitPoly, sub_eq_zero] using this
    · have := congrArg (fun q : Polynomial K => q.coeff (i.val + 1)) h0
      simp only [hp, Polynomial.coeff_add, Polynomial.coeff_sub, coeff_bitPoly,
        Polynomial.coeff_C_succ, zero_add, Polynomial.coeff_zero] at this
      cases h1 : x.2 i <;> cases h2 : x'.2 i <;> simp [h1, h2] at this ⊢
  have hdeg : p.natDegree ≤ m := by
    refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
    exact (Polynomial.natDegree_sub_le _ _).trans
      (max_le (natDegree_bitPoly _) (natDegree_bitPoly _))
  refine le_trans (Finset.card_le_card (t := p.roots.toFinset) fun u hu => ?_)
    ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' p).trans hdeg))
  rw [Multiset.mem_toFinset, Polynomial.mem_roots hp0, Polynomial.IsRoot.def, hp]
  have := (Finset.mem_filter.1 hu).2
  simp only [hashK] at this
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_C]
  linear_combination this

/-- `v`, or `1` if `v = 0`. -/
def star (v : K) : K := if v = 0 then 1 else v

omit [Fintype K] in
lemma star_ne_zero (v : K) : star v ≠ 0 := by
  unfold star; split_ifs with h
  · exact one_ne_zero
  · exact h

variable {b : ℕ} (e : Bits b ≃ K)

/-- The extractor, with the input and the seed as pairs. -/
noncomputable def hashExt (r : ℕ) {m : ℕ} (x : Bits b × Bits m) (s : Bits b × Bits b) : Bits r :=
  prefixBits (e.symm (hashK (e x.1, x.2) (e s.1) * star (e s.2)))

omit [Field K] [DecidableEq K] in
lemma card_prefix_K {r : ℕ} (hr : r ≤ b) (z : Bits r) :
    (univ.filter fun w : K => (prefixBits (e.symm w) : Bits r) = z).card = 2 ^ (b - r) := by
  have h1 : (univ.filter fun w : K => (prefixBits (e.symm w) : Bits r) = z).card =
      (univ.filter fun w : Bits b => (prefixBits w : Bits r) = z).card :=
    Finset.card_equiv e.symm fun w => by simp
  have h2 := card_prefix_fiber hr z
  have h3 : 2 ^ b = 2 ^ (b - r) * 2 ^ r := by rw [← pow_add, Nat.sub_add_cancel hr]
  rw [← h1, h3] at h2
  exact Nat.eq_of_mul_eq_mul_right (by positivity) h2

/-- For a fixed seed all fibres have the same size. -/
lemma hashExt_fiber {r m : ℕ} (hr : r ≤ b) (s : Bits b × Bits b) (z : Bits r) :
    (univ.filter fun x : Bits b × Bits m => hashExt e r x s = z).card * 2 ^ r = 2 ^ (b + m) := by
  have h1 : (univ.filter fun x : Bits b × Bits m => hashExt e r x s = z).card =
      ∑ y : Bits m, 2 ^ (b - r) := by
    rw [Finset.card_filter, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Finset.card_filter, ← card_prefix_K e hr z]
    let φ : Bits b ≃ K := e.trans ((Equiv.addRight ((bitPoly y).eval (e s.1))).trans
      (Equiv.mulRight₀ _ (star_ne_zero (e s.2))))
    exact Finset.card_equiv φ fun x => by 
      rw [Finset.mem_filter, Finset.mem_filter]; simp [φ, hashExt, hashK]
  rw [h1, Finset.sum_const, Finset.card_univ, card_bits, smul_eq_mul, mul_assoc, ← pow_add,
    Nat.sub_add_cancel hr, ← pow_add, add_comm]

/-- The collisions of two different inputs. -/
lemma hashExt_collision (he : XorAdd e) {r m : ℕ} (hr : r ≤ b) {x x' : Bits b × Bits m}
    (h : x ≠ x') :
    (univ.filter fun s => hashExt e r x s = hashExt e r x' s).card ≤
      2 ^ b * 2 ^ (b - r) + m * 2 ^ b := by
  classical
  have hsub : ∀ v w : K, (prefixBits (e.symm v) : Bits r) = prefixBits (e.symm w) →
      (prefixBits (e.symm (v - w)) : Bits r) = fun _ => false := by
    intro v w hvw
    have := he.charP
    have h1 : e.symm (v - w) = fun i => xor (e.symm v i) (e.symm w i) := by
      rw [Equiv.symm_apply_eq, he, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
        CharTwo.sub_eq_add]
    funext i
    have h2 := congrFun hvw i
    rw [h1]
    simp only [prefixBits, dite_eq_left (lt_of_lt_of_le i.2 hr)] at h2 ⊢
    rw [h2, Bool.xor_self]
  have hcol : ∀ u : Bits b, (univ.filter fun v : Bits b =>
      hashExt e r x (u, v) = hashExt e r x' (u, v)).card ≤ 2 ^ (b - r) +
        if hashK (e x.1, x.2) (e u) = hashK (e x'.1, x'.2) (e u) then 2 ^ b else 0 := by
    intro u
    split_ifs with hu
    · refine (Finset.card_filter_le _ _).trans ?_
      rw [Finset.card_univ, card_bits]; exact Nat.le_add_left _ _
    · rw [add_zero]
      set δ := hashK (e x.1, x.2) (e u) - hashK (e x'.1, x'.2) (e u) with hδ
      have hδ0 : δ ≠ 0 := sub_ne_zero.2 hu
      -- `v ↦ δ v` maps the collisions into the kernel of the prefix map; `v = 0` goes to `0`
      rw [← card_prefix_K e hr (fun _ => false)]
      refine Finset.card_le_card_of_injOn (fun v => δ * e v) (fun v hv => ?_) ?_
      · have hv' := (Finset.mem_filter.1 (Finset.mem_coe.1 hv)).2
        refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩)
        by_cases h0 : e v = 0
        · beta_reduce
          rw [h0, mul_zero]
          have := he.zero
          rw [show e.symm 0 = fun _ => false from (Equiv.symm_apply_eq e).2 this.symm]
          funext i; simp [prefixBits]
        · have := hsub _ _ hv'
          simp only [star, ite_eq_right h0] at this
          rwa [← sub_mul] at this
      · intro v _ w _ hvw
        exact e.injective (mul_left_cancel₀ hδ0 hvw)
  have hne : ((e x.1, x.2) : K × Bits m) ≠ (e x'.1, x'.2) := by
    intro h0
    exact h (Prod.ext (e.injective (congrArg Prod.fst h0)) (by simpa using congrArg Prod.snd h0))
  rw [Finset.card_filter, Fintype.sum_prod_type]
  simp only [← Finset.card_filter]
  refine (Finset.sum_le_sum fun u _ => hcol u).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, card_bits, smul_eq_mul,
    ← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
  refine Nat.add_le_add_left (Nat.mul_le_mul_right _ ?_) _
  refine le_trans (le_of_eq ?_) (card_hash_eq hne)
  exact Finset.card_equiv e fun u => by simp

end Hash

/-- The extractor on strings: `x` is split into `x₀` (`b` bits) and the other bits, and the seed into
`u` and `v`. If `b > n`, which does not occur for large `n`, the output is constant. -/
noncomputable def seededHash {K : Type} [Field K] [DecidableEq K] {b : ℕ} (e : Bits b ≃ K) (n r : ℕ)
    (x : Bits n) (s : Bits (2 * b)) : Bits r :=
  if h : b ≤ n then
    hashExt e r (splitBits b (n - b) (Nat.add_sub_of_le h).symm x) (splitBits b b (two_mul b) s)
  else fun _ => false

/-- `seededHash` is a strong seeded extractor with equal fibres. -/
lemma seededHash_spec {K : Type} [Field K] [DecidableEq K] {n b r : ℕ} {k ε : ℝ} (e : Bits b ≃ K)
    (he : XorAdd e) (hb : b ≤ n) (hr : r ≤ b) (hε : 0 ≤ ε)
    (h : (2 : ℝ) ^ (r : ℝ) * ((2 : ℝ) ^ (-k) + n * (2 : ℝ) ^ (-(b : ℝ))) ≤ (2 * ε) ^ 2) :
    IsSeededExt (seededHash e n r) k ε ∧
      ∀ s z, (univ.filter fun x => seededHash e n r x s = z).card * 2 ^ r = 2 ^ n := by
  let _ : Fintype K := Fintype.ofEquiv _ e
  have hn : n = b + (n - b) := (Nat.add_sub_of_le hb).symm
  let φ := splitBits b (n - b) hn
  let ψ := splitBits b b (two_mul b)
  have hrpow : ∀ j : ℕ, (2 : ℝ) ^ (j : ℝ) = 2 ^ j := fun j => Real.rpow_natCast 2 j
  have hE : seededHash e n r = fun x s => hashExt e r (φ x) (ψ s) := by
    funext x s; rw [seededHash, dite_eq_left hb]
  rw [hE]
  refine ⟨?_, fun s z => ?_⟩
  · refine isSeededExt_of_collision (c := n * (2 : ℝ) ^ (-(b : ℝ))) (by positivity) hε ?_ ?_
    · intro x x' hxx
      have h1 : (univ.filter fun s => hashExt e r (φ x) (ψ s) = hashExt e r (φ x') (ψ s)).card =
          (univ.filter fun s => hashExt e r (φ x) s = hashExt e r (φ x') s).card :=
        Finset.card_equiv ψ fun s => by simp
      have h2 := hashExt_collision e he hr (φ.injective.ne hxx)
      rw [← h1] at h2
      have h3 : ((univ.filter fun s => hashExt e r (φ x) (ψ s) = hashExt e r (φ x') (ψ s)).card : ℝ)
          ≤ 2 ^ b * 2 ^ (b - r) + n * 2 ^ b := by
        refine (Nat.cast_le (α := ℝ).2 h2).trans ?_
        push_cast
        gcongr
        exact Nat.sub_le _ _
      refine h3.trans (le_of_eq ?_)
      rw [card_bits, card_bits, Real.rpow_neg (by norm_num), hrpow]
      have h4 : (2 : ℝ) ^ b = 2 ^ (b - r) * 2 ^ r := by rw [← pow_add, Nat.sub_add_cancel hr]
      push_cast
      rw [two_mul, pow_add, mul_add]
      congr 1
      · rw [mul_assoc]; congr 1; rw [h4]; field_simp
      · field_simp
    · rw [card_bits]; push_cast; rw [← hrpow]; exact h
  · have h1 : (univ.filter fun x => hashExt e r (φ x) (ψ s) = z).card =
        (univ.filter fun x => hashExt e r x (ψ s) = z).card :=
      Finset.card_equiv φ fun x => by simp
    change (univ.filter fun x => hashExt e r (φ x) (ψ s) = z).card * 2 ^ r = 2 ^ n
    rw [h1, hashExt_fiber e hr, ← hn]

/-- `b - 1`, for the length `b = ⌈5 log(n/ε)⌉` of the elements of the field. -/
noncomputable def hashLen (n : ℕ) (ε : ℝ) : ℕ := ⌈5 * Real.logb 2 (n / ε)⌉₊ - 1

/-- The threshold for `n` in (L2). -/
lemma exists_hash_threshold : ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    5 * Real.logb 2 n ≤ 1 / 10 * n ∧ (10 : ℝ) ≤ 1 * n :=
  eventually_atTop.1 ((ev_log 5 (1 / 10) (by norm_num) (by norm_num)).and (ev_lin 10 1 one_pos))

/-- The numerical facts about `b`. -/
lemma hash_params {n : ℕ} {ε : ℝ} (hlog : 5 * Real.logb 2 n ≤ 1 / 10 * n) (hn10 : (10 : ℝ) ≤ 1 * n)
    (hε : (2 : ℝ) ^ (-(1 / 10 * (n : ℝ))) < ε) (hε1 : ε < 1) {b : ℕ} (hbdef : b = hashLen n ε + 1)
    {r : ℕ} (hr : r = 3 * (2 * b) / 10) :
    b ≤ n ∧ 15 ≤ b ∧ ((2 * b : ℕ) : ℝ) ≤ 12 * Real.logb 2 (n / ε) ∧
      (2 : ℝ) ^ (r : ℝ) * ((2 : ℝ) ^ (-(0.9 * n : ℝ)) + n * (2 : ℝ) ^ (-(b : ℝ))) ≤ (2 * ε) ^ 2 := by
  rw [one_mul] at hn10
  have hn0 : (0 : ℝ) < n := by linarith
  have hε0 : 0 < ε := lt_trans (by positivity) hε
  set l := Real.logb 2 (1 / ε) with hl
  have hεl : ε = 2 ^ (-l) := by
    rw [hl, one_div, Real.logb_inv, neg_neg, Real.rpow_logb (by norm_num) (by norm_num) hε0]
  have hl0 : 0 < l := by
    by_contra h
    have : (1 : ℝ) ≤ 2 ^ (-l) := Real.one_le_rpow (by norm_num) (by linarith)
    linarith
  have hl1 : l < n / 10 := by
    rw [hεl, Real.rpow_lt_rpow_left_iff (by norm_num)] at hε
    linarith
  set t := Real.logb 2 n with ht
  have hnt : (n : ℝ) = 2 ^ t := (Real.rpow_logb (by norm_num) (by norm_num) hn0).symm
  have ht3 : 3 ≤ t := by
    rw [ht, Real.le_logb_iff_rpow_le (by norm_num) hn0]
    norm_num
    have : 10 ≤ n := by exact_mod_cast hn10
    omega
  have hℓ : Real.logb 2 (n / ε) = t + l := by
    rw [div_eq_mul_one_div, Real.logb_mul hn0.ne' (by positivity)]
  have hb0 : b = ⌈5 * (t + l)⌉₊ := by
    have : 0 < ⌈5 * (t + l)⌉₊ := Nat.ceil_pos.2 (by positivity)
    rw [hbdef, hashLen, hℓ]; omega
  have hb1 : 5 * (t + l) ≤ b := hb0 ▸ Nat.le_ceil _
  have hb2 : (b : ℝ) < 5 * (t + l) + 1 := hb0 ▸ Nat.ceil_lt_add_one (by positivity)
  have hbn : b ≤ n := by
    have : (b : ℝ) ≤ n := by linarith
    exact_mod_cast this
  have hb15 : 15 ≤ b := by
    have : (15 : ℝ) ≤ b := by linarith
    exact_mod_cast this
  have hr1 : (r : ℝ) ≤ 6 / 10 * b := by
    have : 10 * r ≤ 6 * b := by omega
    have : (10 : ℝ) * r ≤ 6 * b := by exact_mod_cast this
    linarith
  refine ⟨hbn, hb15, ?_, ?_⟩
  · rw [hℓ]; push_cast; linarith
  · rw [mul_add, mul_left_comm, rpow_mul_rpow, rpow_mul_rpow, hnt, rpow_mul_rpow, ← hnt]
    have a1 : (2 : ℝ) ^ ((r : ℝ) + -(0.9 * n)) ≤ 2 ^ (-(2 * l)) := two_rpow_le (by linarith)
    have a2 : (2 : ℝ) ^ (t + ((r : ℝ) + -(b : ℝ))) ≤ 2 ^ (-(2 * l)) := two_rpow_le (by linarith)
    have a3 : (2 : ℝ) ^ (-(2 * l)) = ε ^ 2 := by
      rw [hεl, sq, rpow_mul_rpow]; congr 1; ring
    rw [a3] at a1 a2
    nlinarith [sq_nonneg ε]

section Family

variable (K : ℕ → Type) [∀ j, Field (K j)] [∀ j, DecidableEq (K j)] (e : ∀ j, Bits (j + 1) ≃ K j)

/-- **(L2) for a concrete function.** For every choice of the fields `K j = 𝔽_{2^{j+1}}` and of their
encodings, the functions `seededHash` have the properties of (L2), with `α_ie = 1/10` and
`c_ie = 12`. -/
noncomputable def hashFam (he : ∀ j, XorAdd (e j)) : IEFam (1 / 10) 12 where
  n₀ := exists_hash_threshold.choose
  seed n ε := 2 * (hashLen n ε + 1)
  ext n ε := seededHash (e (hashLen n ε)) n _
  spec n hn ε hε hε1 := by
    obtain ⟨hlog, hn10⟩ := exists_hash_threshold.choose_spec n hn
    obtain ⟨h1, h2, h3, h4⟩ := hash_params hlog hn10 hε hε1 rfl rfl
    have hε0 : 0 ≤ ε := (lt_trans (by positivity) hε).le
    exact ⟨h3, by omega, seededHash_spec _ (he _) h1 (by omega) hε0 h4⟩

end Family

/-- **(L2) holds**, with `α_ie = 1/10` and `c_ie = 12`. -/
theorem seededExtractor : SeededExtractor (1 / 10) 12 := by
  classical
  choose K _ e he using fun j : ℕ => encodings_exist (a := j + 1) (Nat.succ_ne_zero j)
  exact (hashFam K e he).seededExtractor

end Explicit

end Cnmc
