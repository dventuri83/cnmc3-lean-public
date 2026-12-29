/-
# One seed for many blocks: a strong seeded extractor with output longer than its seed

[Li17] needs strong seeded extractors whose output is longer than their seed (it uses [GUV09]).
The (L2) hash outputs at most half of its seed. For sources of small entropy *deficiency* the same
seed can be reused on consecutive blocks: if `H∞(X) ≥ tm - Δ` for `X = (X₁, …, X_t)` with blocks
of `m` bits, then `H̃∞(X₁ | X₂, …, X_t) ≥ m - Δ`, and so on, and a strong extractor with the same
seed `S` on each block gives `(E(X₁, S), …, E(X_t, S), S) ≈ (U, S)` with `t` times the error.

`blockExt E t` is this extractor and `blockExt_spec` is its `IsSExt` property.
-/
import Pseudorandom.CB.Step

open Finset

namespace Prob

variable {Ω ρ ρ' ζ : Type*} [Fintype Ω] [Fintype ρ] [DecidableEq ρ] [Fintype ρ'] [DecidableEq ρ']
  [Fintype ζ] [DecidableEq ζ]

/-- The distance of a pair from uniform is at most the sum of the two conditional distances. -/
lemma dev_pair_out [Nonempty ρ] [Nonempty ρ'] (P : Ω → ℝ) (R1 : Ω → ρ) (R2 : Ω → ρ') (Z : Ω → ζ) :
    dev P (fun ω => (R1 ω, R2 ω)) Z ≤ dev P R1 (fun ω => (Z ω, R2 ω)) + dev P R2 Z := by
  unfold dev
  have h1 : (0 : ℝ) < Fintype.card ρ := by exact_mod_cast Fintype.card_pos
  have h2 : (0 : ℝ) < Fintype.card ρ' := by exact_mod_cast Fintype.card_pos
  rw [← mul_add]
  gcongr 1 / 2 * ?_
  have key : ∀ r1 r2 z, |law P (fun ω => ((R1 ω, R2 ω), Z ω)) ((r1, r2), z) -
      law P Z z / Fintype.card (ρ × ρ')| ≤
      |law P (fun ω => (R1 ω, (Z ω, R2 ω))) (r1, (z, r2)) -
        law P (fun ω => (Z ω, R2 ω)) (z, r2) / Fintype.card ρ| +
      |law P (fun ω => (R2 ω, Z ω)) (r2, z) - law P Z z / Fintype.card ρ'| / Fintype.card ρ := by
    intro r1 r2 z
    have e1 : law P (fun ω => ((R1 ω, R2 ω), Z ω)) ((r1, r2), z) =
        law P (fun ω => (R1 ω, (Z ω, R2 ω))) (r1, (z, r2)) :=
      law_congr P fun ω => by simp only [Prod.mk.injEq]; tauto
    have e2 : law P (fun ω => (Z ω, R2 ω)) (z, r2) = law P (fun ω => (R2 ω, Z ω)) (r2, z) :=
      law_congr P fun ω => by simp [Prod.ext_iff, and_comm]
    rw [e1, Fintype.card_prod, Nat.cast_mul, ← abs_of_pos h1, ← abs_div, abs_of_pos h1]
    rw [e2]
    calc _ = |(law P (fun ω => (R1 ω, (Z ω, R2 ω))) (r1, (z, r2)) -
            law P (fun ω => (R2 ω, Z ω)) (r2, z) / Fintype.card ρ) +
          (law P (fun ω => (R2 ω, Z ω)) (r2, z) - law P Z z / Fintype.card ρ') /
            Fintype.card ρ| := by
          congr 1; field_simp; ring
      _ ≤ _ := abs_add_le _ _
  calc ∑ r : ρ × ρ', ∑ z, |law P (fun ω => ((R1 ω, R2 ω), Z ω)) (r, z) -
        law P Z z / Fintype.card (ρ × ρ')|
      ≤ ∑ r : ρ × ρ', ∑ z, (|law P (fun ω => (R1 ω, (Z ω, R2 ω))) (r.1, (z, r.2)) -
          law P (fun ω => (Z ω, R2 ω)) (z, r.2) / Fintype.card ρ| +
        |law P (fun ω => (R2 ω, Z ω)) (r.2, z) - law P Z z / Fintype.card ρ'| /
          Fintype.card ρ) := sum_le_sum fun r _ => sum_le_sum fun z _ => key r.1 r.2 z
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [sum_add_distrib]
      congr 1
      · simp only [Fintype.sum_prod_type]
        exact sum_congr rfl fun _ _ => sum_comm
      · rw [sum_comm]
        simp only [sum_const, card_univ, nsmul_eq_mul]
        refine sum_congr rfl fun _ _ => ?_
        rw [← sum_div, ← mul_div_assoc, mul_div_cancel_left₀ _ h1.ne']

/-- An output map that is a bijection does not increase the distance from uniform. -/
lemma dev_out_equiv_le [Nonempty ρ] (P : Ω → ℝ) (R : Ω → ρ) (Z : Ω → ζ) (e : ρ ≃ ρ') :
    dev P (fun ω => e (R ω)) Z ≤ dev P R Z := by
  refine dev_out_le P R Z e fun r' => ?_
  have : (univ.filter fun r => e r = r') = {e.symm r'} := by
    ext r; simp [Equiv.apply_eq_iff_eq_symm_apply]
  rw [this, card_singleton, Nat.cast_one, one_mul, Fintype.card_congr e]

/-- If the seed is independent of `T`, its distance from uniform given `T` is its plain distance. -/
lemma dev_indep_le {σ τ : Type*} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]
    {P : Ω → ℝ} (hP : ∀ ω, 0 ≤ P ω) {S : Ω → σ} {T : Ω → τ} (h : Indep P S T) :
    dev P S T ≤ sdU P S := by
  by_cases hM : mass P = 0
  · have : dev P S T = 0 := by
      unfold dev
      simp [law_eq_zero_of_mass_zero hP hM]
    rw [this]; exact sdU_nonneg P S
  have hM0 : 0 < mass P := lt_of_le_of_ne (mass_nonneg hP) (Ne.symm hM)
  apply le_of_eq
  unfold dev sdU
  congr 1
  refine sum_congr rfl fun s _ => ?_
  have e1 : ∀ t, |law P (fun ω => (S ω, T ω)) (s, t) - law P T t / Fintype.card σ| =
      law P T t / mass P * |law P S s - mass P / Fintype.card σ| := by
    intro t
    have := h s t
    rw [show law P (fun ω => (S ω, T ω)) (s, t) = law P S s * law P T t / mass P by
      rw [eq_div_iff hM, this]]
    conv_rhs => rw [← abs_of_nonneg (div_nonneg (law_nonneg hP T t) hM0.le), ← abs_mul]
    congr 1; field_simp
  simp_rw [e1, ← sum_mul, ← sum_div, sum_law]
  rw [show (∑ ω, P ω) = mass P from rfl, div_self hM, one_mul]

/-- `H̃∞(A | T) ≥ H∞(A, T) - log |T|`. -/
lemma condMinEnt_of_minEnt_pair {α τ : Type*} [Fintype α] [DecidableEq α] [Fintype τ]
    [DecidableEq τ] {P : Ω → ℝ} (hP : ∀ ω, 0 ≤ P ω) {A : Ω → α} {T : Ω → τ} {k ℓ : ℝ}
    (hT : (Fintype.card τ : ℝ) ≤ 2 ^ ℓ) (h : MinEnt P (fun ω => (A ω, T ω)) k) :
    CondMinEnt P A T (k - ℓ) := by
  refine ⟨fun _ => (2 : ℝ) ^ (-k) * mass P, fun a t => h (a, t), ?_⟩
  rw [sum_const, card_univ, nsmul_eq_mul]
  calc (Fintype.card τ : ℝ) * (2 ^ (-k) * mass P) ≤ 2 ^ ℓ * (2 ^ (-k) * mass P) :=
        mul_le_mul_of_nonneg_right hT (mul_nonneg (by positivity) (mass_nonneg hP))
    _ = _ := by rw [← mul_assoc, ← Real.rpow_add (by norm_num)]; ring_nf

/-- `H∞(T) ≥ H∞(A, T) - log |A|`. -/
lemma minEnt_snd_of_pair {α τ : Type*} [Fintype α] [DecidableEq α] [Fintype τ]
    [DecidableEq τ] {P : Ω → ℝ} (hP : ∀ ω, 0 ≤ P ω) {A : Ω → α} {T : Ω → τ} {k ℓ : ℝ}
    (hA : (Fintype.card α : ℝ) ≤ 2 ^ ℓ) (h : MinEnt P (fun ω => (A ω, T ω)) k) :
    MinEnt P T (k - ℓ) := by
  intro t
  rw [← law_snd P A T t]
  calc ∑ a, law P (fun ω => (A ω, T ω)) (a, t) ≤ ∑ _a : α, (2 : ℝ) ^ (-k) * mass P :=
        sum_le_sum fun a _ => h (a, t)
    _ = (Fintype.card α : ℝ) * (2 ^ (-k) * mass P) := by rw [sum_const, card_univ, nsmul_eq_mul]
    _ ≤ 2 ^ ℓ * (2 ^ (-k) * mass P) :=
        mul_le_mul_of_nonneg_right hA (mul_nonneg (by positivity) (mass_nonneg hP))
    _ = _ := by rw [← mul_assoc, ← Real.rpow_add (by norm_num)]; ring_nf

/-- The block extractor: the same seed on each of `t` blocks. -/
def blockExt {α σ ρ : Type*} (E : α → σ → ρ) (t : ℕ) (x : Fin t → α) (s : σ) : Fin t → ρ :=
  fun i => E (x i) s

lemma blockExt_succ {α σ ρ : Type*} (E : α → σ → ρ) (t : ℕ) (x : Fin (t + 1) → α) (s : σ) :
    blockExt E (t + 1) x s = Fin.consEquiv (fun _ => ρ) (E (x 0) s, blockExt E t (Fin.tail x) s) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [blockExt, Fin.consEquiv, Fin.tail]

lemma fin_cons_iff {α : Type*} {t : ℕ} (x : Fin (t + 1) → α) (a : α) (v : Fin t → α) :
    (x 0 = a ∧ Fin.tail x = v) ↔ x = Fin.cons a v := by
  constructor
  · rintro ⟨h1, h2⟩; rw [← Fin.cons_self_tail x, h1, h2]
  · rintro rfl; simp

variable {α σ : Type*} [Fintype α] [DecidableEq α] [Fintype σ] [DecidableEq σ]

/-- The block extractor on a source of deficiency `Δ`, block by block (probabilistic form). -/
theorem blockExt_dev [Nonempty α] [Nonempty ρ] [Nonempty σ] {P : Ω → ℝ} (hP : ∀ ω, 0 ≤ P ω)
    {E : α → σ → ρ} {k ε m Δ s0 : ℝ} (hε : 0 ≤ ε) (hE : IsSExt E k ε)
    (hα : (Fintype.card α : ℝ) ≤ 2 ^ m) (hk : k + s0 ≤ m - Δ) :
    ∀ (t : ℕ) (X : Ω → Fin t → α) (S : Ω → σ), Indep P X S → MinEnt P X (t * m - Δ) →
      dev P (fun ω => blockExt E t (X ω) (S ω)) S ≤
        t * ((ε + 2 ^ (-s0)) * mass P + sdU P S) := by
  intro t
  induction t with
  | zero =>
    intro X S _ _
    have : dev P (fun ω => blockExt E 0 (X ω) (S ω)) S = 0 := by
      unfold dev
      refine mul_eq_zero_of_right _ (sum_eq_zero fun r _ => sum_eq_zero fun z _ => ?_)
      rw [law_congr P (Y := S) (b := z) fun ω => by simp [Prod.ext_iff, Subsingleton.elim _ r]]
      simp
    rw [this]; simp
  | succ t ih =>
    intro X S hI hX
    set A : Ω → α := fun ω => X ω 0 with hAdef
    set T : Ω → Fin t → α := fun ω => Fin.tail (X ω) with hTdef
    have hm0 : (0 : ℝ) ≤ 2 ^ m := by positivity
    have hcardT : (Fintype.card (Fin t → α) : ℝ) ≤ 2 ^ (t * m) := by
      rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, mul_comm, Real.rpow_mul (by norm_num),
        Real.rpow_natCast]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) hα t
    have hpair : MinEnt P (fun ω => (A ω, T ω)) ((↑(t + 1) : ℝ) * m - Δ) := by
      intro p
      rw [law_congr P (Y := X) (b := Fin.cons p.1 p.2) fun ω => by
        rw [← fin_cons_iff]; simp [hAdef, hTdef, Prod.ext_iff]]
      exact hX _
    have hcond : CondMinEnt P A T (k + s0) := by
      refine condMinEnt_mono ?_ hP (condMinEnt_of_minEnt_pair hP hcardT hpair)
      push_cast; linarith
    have hTent : MinEnt P T (t * m - Δ) := by
      have := minEnt_snd_of_pair hP hα hpair
      intro v; have h := this v; push_cast at h; convert h using 3; ring
    have hIT : Indep P T S := indep_comp (fun x => Fin.tail x) id hI
    have hMk : Markov P A T S := fun v =>
      indep_comp (fun x => x 0) id (indep_fib_left hP (fun x => Fin.tail x) v hI)
    have hS : dev P S T ≤ sdU P S := dev_indep_le hP (indep_symm hIT)
    have h1 : dev P (fun ω => E (A ω) (S ω)) (fun ω => (T ω, S ω)) ≤
        (ε + 2 ^ (-s0)) * mass P + sdU P S :=
      ext_step (A := A) (B := S) (Z := T) hP hMk (fun a _ => a) (fun b _ => b) hε hE hS hcond
    have h1' : dev P (fun ω => E (A ω) (S ω)) (fun ω => (S ω, blockExt E t (T ω) (S ω))) ≤
        (ε + 2 ^ (-s0)) * mass P + sdU P S :=
      (dev_le_of_ae (P := P) (R := fun ω => E (A ω) (S ω)) (C := fun ω => (T ω, S ω))
        (C' := fun ω => (S ω, blockExt E t (T ω) (S ω)))
        (fun p : (Fin t → α) × σ => (p.2, blockExt E t p.1 p.2)) fun _ _ => rfl).trans h1
    have h2 := ih T S hIT hTent
    have h3 := dev_pair_out P (fun ω => E (A ω) (S ω)) (fun ω => blockExt E t (T ω) (S ω)) S
    have h4 := dev_out_equiv_le P
      (fun ω => (E (A ω) (S ω), blockExt E t (T ω) (S ω))) S (Fin.consEquiv (fun _ => ρ))
    have e : (fun ω => blockExt E (t + 1) (X ω) (S ω)) =
        fun ω => Fin.consEquiv (fun _ => ρ) (E (A ω) (S ω), blockExt E t (T ω) (S ω)) := by
      funext ω; exact blockExt_succ E t (X ω) (S ω)
    rw [e]; push_cast; linarith

section Canonical

variable {β : Type*} [Fintype β] [DecidableEq β]

/-- The joint weights of a source `PX` and an independent uniform seed. -/
noncomputable def seedW (PX : β → ℝ) (p : β × σ) : ℝ := PX p.1 / Fintype.card σ

lemma law_seedW_fst (PX : β → ℝ) (x : β) [Nonempty σ] :
    law (seedW (σ := σ) PX) Prod.fst x = PX x := by
  unfold law seedW
  rw [Fintype.sum_prod_type]
  rw [sum_eq_single x (fun y _ hy => by simp [hy]) (by simp)]
  simp only [if_true, sum_const, card_univ, nsmul_eq_mul]
  have : (0 : ℝ) < Fintype.card σ := by exact_mod_cast Fintype.card_pos
  field_simp

lemma law_seedW_snd (PX : β → ℝ) (h1 : ∑ x, PX x = 1) (s : σ) :
    law (seedW PX) Prod.snd s = 1 / Fintype.card σ := by
  unfold law seedW
  rw [Fintype.sum_prod_type]
  simp only [sum_ite_eq', mem_univ, if_true]
  rw [← sum_div, h1]

lemma law_seedW_pair (PX : β → ℝ) (x : β) (s : σ) :
    law (seedW PX) (fun p : β × σ => (p.1, p.2)) (x, s) = PX x / Fintype.card σ := by
  unfold law seedW
  rw [sum_eq_single (x, s) (fun p _ hp => by simp [hp]) (by simp)]
  simp

lemma mass_seedW (PX : β → ℝ) (h1 : ∑ x, PX x = 1) [Nonempty σ] : mass (seedW (σ := σ) PX) = 1 := by
  rw [mass, ← sum_law _ (Prod.snd : β × σ → σ)]
  simp only [law_seedW_snd PX h1, sum_const, card_univ, nsmul_eq_mul]
  have : (0 : ℝ) < Fintype.card σ := by exact_mod_cast Fintype.card_pos
  field_simp

/-- `IsSExt` from the conditional-distance form on the canonical space. -/
lemma isSExt_of_dev [Nonempty σ] {E : β → σ → ρ} {k ε : ℝ}
    (h : ∀ PX : β → ℝ, (∀ x, 0 ≤ PX x) → ∑ x, PX x = 1 → (∀ x, PX x ≤ (2 : ℝ) ^ (-k)) →
      dev (seedW PX) (fun p : β × σ => E p.1 p.2) Prod.snd ≤ ε) : IsSExt E k ε := by
  intro PX h0 h1 hk
  refine le_trans (le_of_eq ?_) (h PX h0 h1 hk)
  unfold dev
  congr 1
  rw [sum_comm]
  refine sum_congr rfl fun o _ => sum_congr rfl fun s _ => ?_
  rw [law_seedW_snd PX h1]
  congr 1
  rw [one_div_mul_one_div, div_div, mul_comm (Fintype.card σ : ℝ)]
  congr 1
  unfold law seedW
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_eq_single s (fun s' _ hs' => by simp [hs']) (by simp)]
  by_cases hx : E x s = o
  · simp only [hx, and_self, if_true]; ring
  · simp [hx]

lemma indep_seedW (PX : β → ℝ) (h1 : ∑ x, PX x = 1) [Nonempty σ] :
    Indep (seedW (σ := σ) PX) Prod.fst Prod.snd := by
  intro x s
  rw [law_seedW_pair, mass_seedW PX h1, law_seedW_fst, law_seedW_snd PX h1]
  ring

lemma sdU_seedW (PX : β → ℝ) (h1 : ∑ x, PX x = 1) [Nonempty σ] :
    sdU (seedW (σ := σ) PX) Prod.snd = 0 := by
  unfold sdU
  simp [law_seedW_snd PX h1, mass_seedW PX h1]

end Canonical

/-- **One seed for many blocks.** If `E` is a strong `(k, ε)`-extractor on blocks with at most
`2^m` values and `k + s ≤ m - Δ`, then the block extractor on `t` blocks is a strong
`(t m - Δ, t (ε + 2^{-s}))`-extractor. -/
theorem blockExt_spec [Nonempty α] [Nonempty ρ] [Nonempty σ] {E : α → σ → ρ} {k ε m Δ s0 : ℝ}
    (hε : 0 ≤ ε) (hE : IsSExt E k ε) (hα : (Fintype.card α : ℝ) ≤ 2 ^ m) (hk : k + s0 ≤ m - Δ)
    (t : ℕ) : IsSExt (blockExt E t) (t * m - Δ) (t * (ε + 2 ^ (-s0))) := by
  refine isSExt_of_dev fun PX h0 h1 hk' => ?_
  have hP : ∀ p, 0 ≤ seedW (σ := σ) PX p := fun p => div_nonneg (h0 _) (Nat.cast_nonneg _)
  have hX : MinEnt (seedW (σ := σ) PX) Prod.fst (t * m - Δ) := by
    intro x; rw [law_seedW_fst, mass_seedW PX h1, mul_one]; exact hk' x
  have := blockExt_dev hP hε hE hα hk t Prod.fst Prod.snd (indep_seedW PX h1) hX
  rw [mass_seedW PX h1, sdU_seedW PX h1] at this
  simpa using this

end Prob
