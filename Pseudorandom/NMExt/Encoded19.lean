/-
Part of the proof of (L1): Theorem 11.2.19 of Chattopadhyay's thesis (2016), in the form of
a decomposition of the distribution of
`Φ₁₂(x₁, x₂) ⊙ Φ₃₄(x₃, x₄) + Φ₅₆(x₅, x₆) ⊙ Φ₇₈(x₇, x₈)` into a part with small collision
probability and a part of small mass.
-/
import Mathlib
import Pseudorandom.NMExt.Collision

open Finset
open scoped Pointwise Combinatorics.Additive

namespace NMExt

open SumProduct4

variable {p : ℕ} [Fact p.Prime]

section Growth

set_option linter.constructorNameAsVariable false in
/-- The sum-product hypothesis `FH` for units in `Φ(S₁ × S₂)`, from Lemma 11.2.13 and
Theorem 11.2.10 (`encoded_growth`), with the injectivity set chosen by a section of `Φ`. -/
lemma fh_encoded (hp : 5 ≤ p) (S₁ S₂ : Finset (ZMod p)) (f₁ f₂ : ZMod p → ZMod p) (T : ℕ)
    (hT : 1 ≤ T) (hT₁ : ∀ s, #(S₁.filter fun y => f₁ y = s) ≤ T)
    (hT₂ : ∀ s, #(S₂.filter fun y => f₂ y = s) ≤ T) (hfix : ∀ x ∈ S₁, f₁ x ≠ x)
    (A₁ : Finset (R4 p)ˣ) (hA : toR A₁ ⊆ (S₁ ×ˢ S₂).image (Φ f₁ f₂)) (l : ℝ) (hl : 1 ≤ l)
    (N : ℕ) (hN : 4 ≤ N) (hNp : p ≤ N ^ 2)
    (hsize : 2 * l ^ 1357 * (4 * T ^ 2 * (p * N) + p * (T + 17) : ℕ) ≤ P2 p / l ^ 183)
    (hbig : spBound (l ^ 1357) * P2 p < (p : ℝ) ^ 3) : FH l 183 1357 A₁ := by
  classical
  rintro A₀ hA₀ hP ⟨hadd, hmul⟩
  -- a section of `Φ` over its image
  let σ : R4 p → ZMod p × ZMod p := fun t =>
    if h : ∃ y ∈ S₁ ×ˢ S₂, Φ f₁ f₂ y = t then h.choose else (0, 0)
  have hσ : ∀ t ∈ toR A₀, σ t ∈ S₁ ×ˢ S₂ ∧ Φ f₁ f₂ (σ t) = t := by
    intro t ht
    have h : ∃ y ∈ S₁ ×ˢ S₂, Φ f₁ f₂ y = t := by
      obtain ⟨y, hy, e⟩ := mem_image.1 (hA (image_subset_image hA₀ ht)); exact ⟨y, hy, e⟩
    simp only [σ, dif_pos h]; exact h.choose_spec
  set G := (toR A₀).image σ
  have hG : G ⊆ S₁ ×ˢ S₂ := fun y hy => by
    obtain ⟨t, ht, rfl⟩ := mem_image.1 hy; exact (hσ t ht).1
  have hinj : Set.InjOn (Φ f₁ f₂) G := by
    rintro _ hy _ hy' h
    obtain ⟨t, ht, rfl⟩ := mem_image.1 hy
    obtain ⟨t', ht', rfl⟩ := mem_image.1 hy'
    rw [(hσ t ht).2, (hσ t' ht').2] at h; rw [h]
  have hAG : toR A₀ ⊆ G.image (Φ f₁ f₂) := fun t ht => by
    rw [← (hσ t ht).2]; exact mem_image_of_mem _ (mem_image_of_mem _ ht)
  have hsize' : 2 * l ^ 1357 * (4 * T ^ 2 * (p * N) + p * (T + 17) : ℕ) ≤ #A₀ := hsize.trans hP
  have key := encoded_growth hp S₁ S₂ f₁ f₂ T hT hT₁ hT₂ hfix G hG hinj A₀ hAG N hN hNp (l ^ 1357)
    (one_le_pow₀ hl) hsize' hadd hmul
  have hA₀le : (#A₀ : ℝ) ≤ P2 p := by
    have : #A₀ ≤ p ^ 2 := by
      calc #A₀ = #(toR A₀) := (card_toR _).symm
        _ ≤ #((S₁ ×ˢ S₂).image (Φ f₁ f₂)) := card_le_card ((image_subset_image hA₀).trans hA)
        _ ≤ #(S₁ ×ˢ S₂) := card_image_le
        _ ≤ #(univ : Finset (ZMod p × ZMod p)) := card_le_univ _
        _ = p ^ 2 := by simp [ZMod.card, sq]
    unfold P2; exact_mod_cast this
  have h0 : 0 ≤ spBound (l ^ 1357) := by
    obtain ⟨C, D, -, h⟩ := PolyBd.spBound
    exact (h _ (one_le_pow₀ hl)).1
  have := key.trans (mul_le_mul_of_nonneg_left hA₀le h0)
  linarith

end Growth

section LayerCake

/-- The `j`-th level set of the multiplicity of `φ` on `Q`. -/
def lvl (Q : Finset (ZMod p × ZMod p)) (φ : ZMod p × ZMod p → R4 p) (j : ℕ) : Finset (R4 p) :=
  (Q.image φ).filter fun t => j ≤ #(Q.filter fun y => φ y = t)

lemma lvl_subset (Q : Finset (ZMod p × ZMod p)) (φ : ZMod p × ZMod p → R4 p) (j : ℕ) :
    lvl Q φ j ⊆ Q.image φ := filter_subset _ _

/-- `Φ` is at most `4`-to-one. -/
lemma card_Φ_fiber_le (hp : 5 ≤ p) (f₁ f₂ : ZMod p → ZMod p) (Q : Finset (ZMod p × ZMod p))
    (t : R4 p) : #(Q.filter fun y => Φ f₁ f₂ y = t) ≤ 4 := by
  refine le_trans (card_le_card fun y hy => ?_) (card_pair_fiber_le hp Q (t 0) (t 1))
  obtain ⟨hyQ, rfl⟩ := mem_filter.1 hy
  exact mem_filter.2 ⟨hyQ, rfl, rfl⟩

lemma sum_ind_le_four (c : ℕ) (hc : c ≤ 4) :
    ∑ k ∈ range 4, ind (k + 1 ≤ c) = c := by
  interval_cases c <;> simp only [sum_range_succ, sum_range_zero, ind] <;> norm_num

/-- **Layer cake**: a sum over `Q` of a function of `φ`, which is at most `4`-to-one, is the sum
over the four level sets of the multiplicity. -/
lemma layer_cake (Q : Finset (ZMod p × ZMod p)) (φ : ZMod p × ZMod p → R4 p)
    (h4 : ∀ t, #(Q.filter fun y => φ y = t) ≤ 4) (F : R4 p → ℝ) :
    ∑ y ∈ Q, F (φ y) = ∑ k ∈ range 4, ∑ t ∈ lvl Q φ (k + 1), F t := by
  rw [← sum_fiberwise_of_maps_to (g := φ) (t := Q.image φ) fun y hy => mem_image_of_mem _ hy]
  have : ∀ t ∈ Q.image φ, ∑ y ∈ Q.filter (fun y => φ y = t), F (φ y) =
      ∑ k ∈ range 4, ind (k + 1 ≤ #(Q.filter fun y => φ y = t)) * F t := by
    intro t _
    rw [sum_congr rfl fun y hy => by rw [(mem_filter.1 hy).2], sum_const, nsmul_eq_mul,
      ← sum_mul, sum_ind_le_four _ (h4 t)]
  rw [sum_congr rfl this, sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [lvl, sum_filter]
  refine sum_congr rfl fun t _ => ?_
  unfold ind; split_ifs <;> simp

end LayerCake

section Piece

/-- All coordinates are nonzero, that is, the point is a unit of `F_p^4`. -/
def nz (t : R4 p) : Prop := ∀ i, t i ≠ 0

instance (t : R4 p) : Decidable (nz t) := by unfold nz; infer_instance

lemma nz_iff_isUnit (t : R4 p) : nz t ↔ IsUnit t := by
  rw [Pi.isUnit_iff]; simp only [isUnit_iff_ne_zero]; rfl

/-- The units lying in a set `L`. -/
def unitsOf (L : Finset (R4 p)) : Finset (R4 p)ˣ := univ.filter fun u => (u : R4 p) ∈ L

lemma toR_unitsOf (L : Finset (R4 p)) : toR (unitsOf L) = L.filter nz := by
  ext t; constructor
  · intro ht
    obtain ⟨u, hu, rfl⟩ := mem_image.1 ht
    exact mem_filter.2 ⟨(mem_filter.1 hu).2, (nz_iff_isUnit _).2 u.isUnit⟩
  · intro ht
    obtain ⟨htL, hnz⟩ := mem_filter.1 ht
    obtain ⟨u, rfl⟩ := (nz_iff_isUnit _).1 hnz
    exact mem_image_of_mem _ (mem_filter.2 ⟨mem_univ _, htL⟩)

lemma card_unitsOf_add (L : Finset (R4 p)) :
    #(unitsOf L) + #(L.filter fun t => ¬ nz t) = #L := by
  rw [← card_toR, toR_unitsOf, card_filter_add_card_filter_not]

lemma unitsOf_mono {L L' : Finset (R4 p)} (h : L ⊆ L') : unitsOf L ⊆ unitsOf L' :=
  fun u hu => mem_filter.2 ⟨mem_univ _, h (mem_filter.1 hu).2⟩

/-- Every triple is counted once. -/
lemma sum_rep_eq_card (L₁ L₂ L₃ : Finset (R4 p)) (F : R4 p → R4 p → R4 p → R4 p) :
    ∑ z, ∑ t₁ ∈ L₁, ∑ t₂ ∈ L₂, ∑ t₃ ∈ L₃, ind (F t₁ t₂ t₃ = z) = #L₁ * #L₂ * #L₃ := by
  rw [sum_comm]
  simp_rw [sum_comm (s := (univ : Finset (R4 p)))]
  have : ∀ t₁ t₂ t₃, ∑ z, ind (F t₁ t₂ t₃ = z) = 1 := fun t₁ t₂ t₃ => by
    simp [ind]
  simp only [this, sum_const, nsmul_eq_mul, mul_one]; ring

/-- One piece of the proof of Theorem 11.2.19: with `t₃ ↦ t₃ α` for a unit `α`, the
representation numbers of `t₁ t₂ + t₃ α` are split into a part with small collision probability
(Lemma 11.2.15 after the decomposition of Lemma 11.2.18) and a part of small mass. -/
lemma piece_good {l : ℝ} (hl : 2 ^ 47 ≤ l) (L₁ L₂ L₃ : Finset (R4 p)) (u : (R4 p)ˣ)
    (h₁ : P2 p / l ≤ #(unitsOf L₁)) (h₁le : (#L₁ : ℝ) ≤ P2 p) (hFH : FH l 183 1357 (unitsOf L₁))
    (h₂ : P2 p / l ≤ #(unitsOf L₂)) (h₂le : (#L₂ : ℝ) ≤ P2 p) (h₃ : P2 p / l ≤ #L₃)
    (h₃le : (#L₃ : ℝ) ≤ P2 p) :
    ∃ G : R4 p → ℝ, (∀ z, 0 ≤ G z ∧
        G z ≤ ∑ t₁ ∈ L₁, ∑ t₂ ∈ L₂, ∑ t₃ ∈ L₃, ind (t₁ * t₂ + t₃ * u = z)) ∧
      (∑ z, G z ^ 2) * (P2 p * l ^ 12) ≤ ((#L₁ : ℝ) * #L₂ * #L₃) ^ 2 ∧
      ∑ z, ((∑ t₁ ∈ L₁, ∑ t₂ ∈ L₂, ∑ t₃ ∈ L₃, ind (t₁ * t₂ + t₃ * u = z)) - G z) ≤
        ((#(L₁.filter fun t => ¬ nz t) : ℝ) + #L₁ / l) * #L₂ * #L₃ +
          #L₁ * #(L₂.filter fun t => ¬ nz t) * #L₃ := by
  have hl1 : 1 ≤ l := le_trans (by norm_num) hl
  have hl0 : 0 < l := by linarith
  set U₁ := unitsOf L₁
  set U₂ := unitsOf L₂
  have hU₁le : (#U₁ : ℝ) ≤ P2 p := by
    have : (#U₁ : ℝ) ≤ #L₁ := by
      exact_mod_cast (card_unitsOf_add L₁) ▸ Nat.le_add_right _ _
    linarith
  have hU₂le : (#U₂ : ℝ) ≤ P2 p := by
    have : (#U₂ : ℝ) ≤ #L₂ := by
      exact_mod_cast (card_unitsOf_add L₂) ▸ Nat.le_add_right _ _
    linarith
  obtain ⟨Ap, At, hAp, hAt, hdis, hcard, hPF, hTF⟩ := decomposition hl U₁ h₁ hU₁le hFH
  set A₃ := u • L₃
  have hA₃ : #A₃ = #L₃ := card_smul_finset _ _
  have hcol := collision_good l hl1 Ap At U₂ A₃ hdis hPF hTF h₂ hU₂le (by rwa [hA₃])
    (by rwa [hA₃])
  set G : R4 p → ℝ := fun z =>
    ∑ a₁ ∈ toR Ap ∪ toR At, ∑ a₂ ∈ U₂, ∑ a₃ ∈ A₃, ind (a₁ * a₂ + a₃ = z)
  -- the full representation numbers, written over `A₃`
  have hR : ∀ z, ∑ t₁ ∈ L₁, ∑ t₂ ∈ L₂, ∑ t₃ ∈ L₃, ind (t₁ * t₂ + t₃ * u = z) =
      ∑ t₁ ∈ L₁, ∑ a₂ ∈ U₂, ∑ a₃ ∈ A₃, ind (t₁ * a₂ + a₃ = z) +
        ∑ t₁ ∈ L₁, ∑ t₂ ∈ L₂.filter (fun t => ¬ nz t), ∑ a₃ ∈ A₃, ind (t₁ * t₂ + a₃ = z) := by
    intro z
    rw [← sum_add_distrib]
    refine sum_congr rfl fun t₁ _ => ?_
    have e₃ : ∀ t₂, ∑ t₃ ∈ L₃, ind (t₁ * t₂ + t₃ * u = z) = ∑ a₃ ∈ A₃, ind (t₁ * t₂ + a₃ = z) := by
      intro t₂
      rw [show A₃ = L₃.image (fun t => u • t) from rfl,
        sum_image fun y _ y' _ h => MulAction.injective u h]
      refine sum_congr rfl fun t₃ _ => ?_
      simp only [Units.smul_def, smul_eq_mul, mul_comm (u : R4 p) t₃]
    simp_rw [e₃]
    rw [← sum_filter_add_sum_filter_not L₂ nz]
    congr 1
    rw [← toR_unitsOf, sum_image fun x _ y _ h => Units.val_injective h]
  refine ⟨G, fun z => ⟨?_, ?_⟩, ?_, ?_⟩
  · exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => ind_nonneg _
  · rw [hR z]
    refine le_add_of_le_of_nonneg ?_
      (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => ind_nonneg _)
    refine sum_le_sum_of_subset_of_nonneg ?_
      fun _ _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => ind_nonneg _
    have : toR U₁ ⊆ L₁ := by rw [toR_unitsOf]; exact filter_subset _ _
    exact union_subset ((image_subset_image hAp).trans this) ((image_subset_image hAt).trans this)
  · refine hcol.trans ?_
    rw [hA₃]
    have hApt : (#Ap : ℝ) + #At ≤ #L₁ := by
      have h1 : #Ap + #At ≤ #U₁ := by
        rw [← card_union_of_disjoint hdis]; exact card_le_card (union_subset hAp hAt)
      have h2 : #U₁ ≤ #L₁ := (card_unitsOf_add L₁) ▸ Nat.le_add_right _ _
      exact_mod_cast h1.trans h2
    have hU₂L : (#U₂ : ℝ) ≤ #L₂ := by
      exact_mod_cast (card_unitsOf_add L₂) ▸ Nat.le_add_right _ _
    gcongr
  · -- the mass of the remaining part
    have hGsum : ∑ z, G z = ((#Ap : ℝ) + #At) * #U₂ * #L₃ := by
      simp only [G]
      have e : ∀ z, ∑ a₁ ∈ toR Ap ∪ toR At, ∑ a₂ ∈ U₂, ∑ a₃ ∈ A₃, ind (a₁ * a₂ + a₃ = z) =
          ∑ a₁ ∈ toR Ap ∪ toR At, ∑ a₂ ∈ toR U₂, ∑ a₃ ∈ A₃, ind (a₁ * a₂ + a₃ = z) := fun z =>
        sum_congr rfl fun _ _ => by rw [sum_image fun x _ y _ h => Units.val_injective h]
      simp_rw [e]
      rw [sum_rep_eq_card (toR Ap ∪ toR At) (toR U₂) A₃ fun a b c => a * b + c,
        card_union_of_disjoint (disjoint_toR hdis), card_toR, card_toR, card_toR, hA₃]
      push_cast; ring
    have hRsum : ∑ z, ∑ t₁ ∈ L₁, ∑ t₂ ∈ L₂, ∑ t₃ ∈ L₃, ind (t₁ * t₂ + t₃ * u = z) =
        (#L₁ : ℝ) * #L₂ * #L₃ := sum_rep_eq_card L₁ L₂ L₃ fun a b c => a * b + c * u
    rw [sum_sub_distrib, hRsum, hGsum]
    have h1 : (#U₁ : ℝ) ≤ #Ap + #At + #U₁ / l := hcard
    have h2 : (#U₁ : ℝ) + #(L₁.filter fun t => ¬ nz t) = #L₁ := by
      exact_mod_cast card_unitsOf_add L₁
    have h3 : (#U₂ : ℝ) + #(L₂.filter fun t => ¬ nz t) = #L₂ := by
      exact_mod_cast card_unitsOf_add L₂
    set d₁ : ℝ := (#(L₁.filter fun t => ¬ nz t) : ℝ)
    set d₂ : ℝ := (#(L₂.filter fun t => ¬ nz t) : ℝ)
    have hU₁l : (#U₁ : ℝ) / l ≤ #L₁ / l := by
      have : (#U₁ : ℝ) ≤ #L₁ := by
        exact_mod_cast (card_unitsOf_add L₁) ▸ Nat.le_add_right _ _
      exact div_le_div_of_nonneg_right this hl0.le
    have hd₂ : 0 ≤ d₂ := by positivity
    have hd₁ : 0 ≤ d₁ := by positivity
    have hL₃ : (0 : ℝ) ≤ #L₃ := by positivity
    have hL₁l : (0 : ℝ) ≤ #L₁ / l := by positivity
    have hU₂ : (0 : ℝ) ≤ #U₂ := by positivity
    -- `|L₁||L₂| - (|Ap| + |At|)|U₂| ≤ (d₁ + |L₁|/l)|L₂| + |L₁| d₂`
    have key : (#L₁ : ℝ) * #L₂ - (#Ap + #At) * #U₂ ≤ (d₁ + #L₁ / l) * #L₂ + #L₁ * d₂ := by
      have hA : (#L₁ : ℝ) - (d₁ + #L₁ / l) ≤ #Ap + #At := by linarith
      have := mul_le_mul_of_nonneg_right hA hU₂
      nlinarith
    nlinarith

end Piece

section Assembly

/-- The index set of the triples of levels. -/
def K3 : Finset (ℕ × ℕ × ℕ) := range 4 ×ˢ range 4 ×ˢ range 4

lemma sum_K3 (F : ℕ → ℕ → ℕ → ℝ) :
    ∑ k ∈ K3, F k.1 k.2.1 k.2.2 = ∑ k₁ ∈ range 4, ∑ k₂ ∈ range 4, ∑ k₃ ∈ range 4, F k₁ k₂ k₃ := by
  unfold K3; rw [sum_product]; refine sum_congr rfl fun _ _ => ?_; rw [sum_product]

lemma sum_K3_mul (a b c : ℕ → ℝ) :
    ∑ k ∈ K3, a k.1 * b k.2.1 * c k.2.2 =
      (∑ k ∈ range 4, a k) * (∑ k ∈ range 4, b k) * (∑ k ∈ range 4, c k) := by
  rw [sum_K3 (fun k₁ k₂ k₃ => a k₁ * b k₂ * c k₃), sum_mul_sum, sum_mul]
  refine sum_congr rfl fun _ _ => ?_
  rw [sum_mul]; refine sum_congr rfl fun _ _ => ?_
  rw [mul_sum]

/-- The layer cake for three variables at once. -/
lemma layer_cake3 (Q₁ Q₂ Q₃ : Finset (ZMod p × ZMod p)) (φ₁ φ₂ φ₃ : ZMod p × ZMod p → R4 p)
    (h₁ : ∀ t, #(Q₁.filter fun y => φ₁ y = t) ≤ 4) (h₂ : ∀ t, #(Q₂.filter fun y => φ₂ y = t) ≤ 4)
    (h₃ : ∀ t, #(Q₃.filter fun y => φ₃ y = t) ≤ 4) (H : R4 p → R4 p → R4 p → ℝ) :
    ∑ y₁ ∈ Q₁, ∑ y₂ ∈ Q₂, ∑ y₃ ∈ Q₃, H (φ₁ y₁) (φ₂ y₂) (φ₃ y₃) =
      ∑ k ∈ K3, ∑ t₁ ∈ lvl Q₁ φ₁ (k.1 + 1), ∑ t₂ ∈ lvl Q₂ φ₂ (k.2.1 + 1),
        ∑ t₃ ∈ lvl Q₃ φ₃ (k.2.2 + 1), H t₁ t₂ t₃ := by
  rw [sum_K3 fun k₁ k₂ k₃ => ∑ t₁ ∈ lvl Q₁ φ₁ (k₁ + 1), ∑ t₂ ∈ lvl Q₂ φ₂ (k₂ + 1),
    ∑ t₃ ∈ lvl Q₃ φ₃ (k₃ + 1), H t₁ t₂ t₃]
  rw [sum_congr rfl fun y₁ _ => sum_congr rfl fun y₂ _ =>
    layer_cake Q₃ φ₃ h₃ (H (φ₁ y₁) (φ₂ y₂))]
  rw [sum_congr rfl fun y₁ _ => layer_cake Q₂ φ₂ h₂ fun t₂ =>
    ∑ k₃ ∈ range 4, ∑ t₃ ∈ lvl Q₃ φ₃ (k₃ + 1), H (φ₁ y₁) t₂ t₃]
  rw [layer_cake Q₁ φ₁ h₁ fun t₁ => ∑ k₂ ∈ range 4, ∑ t₂ ∈ lvl Q₂ φ₂ (k₂ + 1),
    ∑ k₃ ∈ range 4, ∑ t₃ ∈ lvl Q₃ φ₃ (k₃ + 1), H t₁ t₂ t₃]
  refine sum_congr rfl fun k₁ _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun k₂ _ => ?_
  rw [sum_congr rfl fun t₁ _ => sum_comm, sum_comm]

lemma filter_not_nz_eq (Q : Finset (ZMod p × ZMod p)) (f₁ f₂ : ZMod p → ZMod p) :
    Q.filter (fun y => ¬ nz (Φ f₁ f₂ y)) = Q.filter fun y => ∃ i, Φ f₁ f₂ y i = 0 :=
  filter_congr fun y _ => by simp [nz]

/-- The facts on the level sets that the assembly uses. -/
lemma lvl_facts (hp : 5 ≤ p) (S₁ S₂ : Finset (ZMod p)) (f₁ f₂ : ZMod p → ZMod p) (T : ℕ)
    (hT : 1 ≤ T) (hT₂ : ∀ s, #(S₂.filter fun y => f₂ y = s) ≤ T) :
    (∑ k ∈ range 4, (#(lvl (S₁ ×ˢ S₂) (Φ f₁ f₂) (k + 1)) : ℝ)) = #(S₁ ×ˢ S₂) ∧
    (∑ k ∈ range 4, (#((lvl (S₁ ×ˢ S₂) (Φ f₁ f₂) (k + 1)).filter fun t => ¬ nz t) : ℝ)) ≤
      10 * p * T := by
  have h4 := card_Φ_fiber_le hp f₁ f₂ (S₁ ×ˢ S₂)
  constructor
  · have := layer_cake (S₁ ×ˢ S₂) (Φ f₁ f₂) h4 fun _ => 1
    simp only [sum_const, nsmul_eq_mul, mul_one] at this; exact this.symm
  · have := layer_cake (S₁ ×ˢ S₂) (Φ f₁ f₂) h4 fun t => ind (¬ nz t)
    have e : ∀ L : Finset (R4 p), ∑ t ∈ L, ind (¬ nz t) = #(L.filter fun t => ¬ nz t) := by
      intro L; rw [card_filter]; push_cast; rfl
    simp only [e] at this
    rw [← this, show (∑ y ∈ S₁ ×ˢ S₂, ind (¬ nz (Φ f₁ f₂ y))) =
      #((S₁ ×ˢ S₂).filter fun y => ¬ nz (Φ f₁ f₂ y)) by rw [card_filter]; push_cast; rfl,
      filter_not_nz_eq]
    exact_mod_cast card_not_unit_le S₁ S₂ f₁ f₂ T hT hT₂

lemma card_lvl_le (Q : Finset (ZMod p × ZMod p)) (φ : ZMod p × ZMod p → R4 p) (j : ℕ) :
    (#(lvl Q φ j) : ℝ) ≤ P2 p := by
  have : #(lvl Q φ j) ≤ p ^ 2 :=
    calc #(lvl Q φ j) ≤ #(Q.image φ) := card_le_card (lvl_subset _ _ _)
      _ ≤ #Q := card_image_le
      _ ≤ #(univ : Finset (ZMod p × ZMod p)) := card_le_univ _
      _ = p ^ 2 := by simp [ZMod.card, sq]
  unfold P2; exact_mod_cast this

set_option maxRecDepth 20000 in
set_option linter.constructorNameAsVariable false in
/-- **Theorem 11.2.19** (collision form, with explicit parameters). Let `X₁, …, X₈` be uniform on
`S₁, …, S₈ ⊆ F_p`, each of size at least `p / Λ`, let `f₁, …, f₈` take each value at most `T`
times, and let `f₁` have no fixed points. Then the representation numbers of
`Φ₁₂(x₁, x₂) ⊙ Φ₃₄(x₃, x₄) + Φ₅₆(x₅, x₆) ⊙ Φ₇₈(x₇, x₈)` split as `g + b`, where `b` has total
mass at most `(30 T Λ²/p + 12/Λ + 1/l) N` and `∑ g² ≤ N² / (p² l¹²)`, `N = ∏ |S_i|`. The
remaining hypotheses only ask `Λ, T, l` to be small powers of `p`. -/
theorem theorem_11_2_19 (hp : 5 ≤ p) (S : Fin 8 → Finset (ZMod p))
    (f : Fin 8 → ZMod p → ZMod p) (T : ℕ) (hT : 1 ≤ T)
    (hTf : ∀ i s, #((S i).filter fun y => f i y = s) ≤ T) (hfix : ∀ x ∈ S 0, f 0 x ≠ x)
    (Λ l : ℝ) (hΛ : 1 ≤ Λ) (hl : 2 ^ 47 ≤ l) (hlΛ : 2 * Λ ^ 3 ≤ l)
    (hS : ∀ i, (p : ℝ) / Λ ≤ #(S i)) (hunit : 20 * (p : ℝ) * T * Λ ^ 3 ≤ P2 p)
    (N₀ : ℕ) (hN₀ : 4 ≤ N₀) (hN₀p : p ≤ N₀ ^ 2)
    (hsize : 2 * l ^ 1357 * (4 * T ^ 2 * (p * N₀) + p * (T + 17) : ℕ) ≤ P2 p / l ^ 183)
    (hbig : spBound (l ^ 1357) * P2 p < (p : ℝ) ^ 3) :
    ∃ g b : R4 p → ℝ, (∀ z, 0 ≤ g z) ∧ (∀ z, 0 ≤ b z) ∧
      (∀ z, ∑ y₁ ∈ S 0 ×ˢ S 1, ∑ y₂ ∈ S 2 ×ˢ S 3, ∑ y₃ ∈ S 4 ×ˢ S 5, ∑ y₄ ∈ S 6 ×ˢ S 7,
        ind (Φ (f 0) (f 1) y₁ * Φ (f 2) (f 3) y₂ + Φ (f 4) (f 5) y₃ * Φ (f 6) (f 7) y₄ = z) =
          g z + b z) ∧
      ∑ z, b z ≤ (30 * T * Λ ^ 2 / p + 12 / Λ + 1 / l) *
        (#(S 0 ×ˢ S 1) * #(S 2 ×ˢ S 3) * #(S 4 ×ˢ S 5) * #(S 6 ×ˢ S 7)) ∧
      (∑ z, g z ^ 2) * (P2 p * l ^ 12) ≤
        ((#(S 0 ×ˢ S 1) : ℝ) * #(S 2 ×ˢ S 3) * #(S 4 ×ˢ S 5) * #(S 6 ×ˢ S 7)) ^ 2 := by
  have hl1 : 1 ≤ l := le_trans (by norm_num) hl
  have hl0 : 0 < l := by linarith
  have hΛ0 : 0 < Λ := by linarith
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hP : 0 < P2 p := by positivity
  have hFH : ∀ k, FH l 183 1357 (unitsOf (lvl (S 0 ×ˢ S 1) (Φ (f 0) (f 1)) (k + 1))) := by
    intro k
    have hsub : toR (unitsOf (lvl (S 0 ×ˢ S 1) (Φ (f 0) (f 1)) (k + 1))) ⊆
        (S 0 ×ˢ S 1).image (Φ (f 0) (f 1)) := by
      rw [toR_unitsOf]; exact (filter_subset _ _).trans (lvl_subset _ _ _)
    have h := fh_encoded hp (S 0) (S 1) (f 0) (f 1) T hT (hTf 0) (hTf 1) hfix
      (unitsOf (lvl (S 0 ×ˢ S 1) (Φ (f 0) (f 1)) (k + 1))) hsub l hl1 N₀ hN₀ hN₀p
    have h' := h hsize
    exact h' hbig
  clear hsize hbig
  set Q₁ := S 0 ×ˢ S 1
  set Q₂ := S 2 ×ˢ S 3
  set Q₃ := S 4 ×ˢ S 5
  set Q₄ := S 6 ×ˢ S 7
  set φ₁ := Φ (f 0) (f 1)
  set φ₂ := Φ (f 2) (f 3)
  set φ₃ := Φ (f 4) (f 5)
  set φ₄ := Φ (f 6) (f 7)
  set L₁ : ℕ → Finset (R4 p) := fun k => lvl Q₁ φ₁ (k + 1)
  set L₂ : ℕ → Finset (R4 p) := fun k => lvl Q₂ φ₂ (k + 1)
  set L₃ : ℕ → Finset (R4 p) := fun k => lvl Q₃ φ₃ (k + 1)
  set c := P2 p / Λ ^ 3
  -- sizes of the pair sets
  have hQlow : ∀ i j : Fin 8, P2 p / Λ ^ 2 ≤ (#(S i ×ˢ S j) : ℝ) := by
    intro i j
    rw [card_product]; push_cast
    calc P2 p / Λ ^ 2 = ((p : ℝ) / Λ) * ((p : ℝ) / Λ) := by unfold P2; field_simp
      _ ≤ _ := mul_le_mul (hS i) (hS j) (by positivity) (by positivity)
  obtain ⟨hsum₁, hD₁⟩ := lvl_facts hp (S 0) (S 1) (f 0) (f 1) T hT (hTf 1)
  obtain ⟨hsum₂, hD₂⟩ := lvl_facts hp (S 2) (S 3) (f 2) (f 3) T hT (hTf 3)
  obtain ⟨hsum₃, -⟩ := lvl_facts hp (S 4) (S 5) (f 4) (f 5) T hT (hTf 5)
  have hD₄ : (#(Q₄.filter fun y => ¬ nz (φ₄ y)) : ℝ) ≤ 10 * p * T := by
    rw [filter_not_nz_eq]; exact_mod_cast card_not_unit_le (S 6) (S 7) (f 6) (f 7) T hT (hTf 7)
  -- one nonunit level set is small
  have hd_le : ∀ (L : ℕ → Finset (R4 p)) (k : ℕ), k ∈ range 4 →
      (∑ k ∈ range 4, (#((L k).filter fun t => ¬ nz t) : ℝ)) ≤ 10 * p * T →
      (#((L k).filter fun t => ¬ nz t) : ℝ) ≤ 10 * p * T := fun L k hk h =>
    le_trans (single_le_sum (f := fun k => (#((L k).filter fun t => ¬ nz t) : ℝ))
      (fun _ _ => by positivity) hk) h
  have hc2 : c / 2 = P2 p / (2 * Λ ^ 3) := by simp only [c]; field_simp
  have h10 : 10 * (p : ℝ) * T ≤ c / 2 := by
    rw [hc2, le_div_iff₀ (by positivity)]; linarith
  have hcl : c / 2 ≥ P2 p / l := by
    rw [hc2, ge_iff_le]; exact div_le_div_of_nonneg_left hP.le (by positivity) hlΛ
  -- the representation numbers of one piece
  set R : (ZMod p × ZMod p) → ℕ × ℕ × ℕ → R4 p → ℝ := fun y₄ k z =>
    ∑ t₁ ∈ L₁ k.1, ∑ t₂ ∈ L₂ k.2.1, ∑ t₃ ∈ L₃ k.2.2, ind (t₁ * t₂ + t₃ * φ₄ y₄ = z)
  have hcnt : ∀ z, ∑ y₁ ∈ Q₁, ∑ y₂ ∈ Q₂, ∑ y₃ ∈ Q₃, ∑ y₄ ∈ Q₄,
      ind (φ₁ y₁ * φ₂ y₂ + φ₃ y₃ * φ₄ y₄ = z) = ∑ y₄ ∈ Q₄, ∑ k ∈ K3, R y₄ k z := by
    intro z
    rw [sum_congr rfl fun y₁ _ => sum_congr rfl fun y₂ _ => sum_comm]
    rw [sum_congr rfl fun y₁ _ => sum_comm, sum_comm]
    refine sum_congr rfl fun y₄ _ => ?_
    exact layer_cake3 Q₁ Q₂ Q₃ φ₁ φ₂ φ₃ (card_Φ_fiber_le hp _ _ _) (card_Φ_fiber_le hp _ _ _)
      (card_Φ_fiber_le hp _ _ _) fun t₁ t₂ t₃ => ind (t₁ * t₂ + t₃ * φ₄ y₄ = z)
  -- the bad mass of one piece
  set sz : (ℕ → Finset (R4 p)) → ℕ → ℝ := fun L k => (#(L k) : ℝ)
  set dz : (ℕ → Finset (R4 p)) → ℕ → ℝ := fun L k => (#((L k).filter fun t => ¬ nz t) : ℝ)
  set bad : (ZMod p × ZMod p) → ℕ × ℕ × ℕ → ℝ := fun y₄ k =>
    ind (¬ nz (φ₄ y₄)) * (sz L₁ k.1 * sz L₂ k.2.1 * sz L₃ k.2.2) +
      ind (sz L₁ k.1 < c) * c * sz L₂ k.2.1 * sz L₃ k.2.2 +
      ind (sz L₂ k.2.1 < c) * sz L₁ k.1 * c * sz L₃ k.2.2 +
      ind (sz L₃ k.2.2 < c) * sz L₁ k.1 * sz L₂ k.2.1 * c +
      (dz L₁ k.1 + sz L₁ k.1 / l) * sz L₂ k.2.1 * sz L₃ k.2.2 +
      sz L₁ k.1 * dz L₂ k.2.1 * sz L₃ k.2.2
  have stepB : ∀ y₄ k, k ∈ K3 → ∃ G : R4 p → ℝ, (∀ z, 0 ≤ G z ∧ G z ≤ R y₄ k z) ∧
      (∑ z, G z ^ 2) * (P2 p * l ^ 12) ≤ (sz L₁ k.1 * sz L₂ k.2.1 * sz L₃ k.2.2) ^ 2 ∧
      ∑ z, (R y₄ k z - G z) ≤ bad y₄ k := by
    intro y₄ k hk
    obtain ⟨hk₁, hk₂, hk₃⟩ : k.1 ∈ range 4 ∧ k.2.1 ∈ range 4 ∧ k.2.2 ∈ range 4 := by
      simpa [K3] using hk
    have hR0 : ∀ z, 0 ≤ R y₄ k z := fun z =>
      sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => ind_nonneg _
    have hRsum : ∑ z, R y₄ k z = sz L₁ k.1 * sz L₂ k.2.1 * sz L₃ k.2.2 :=
      sum_rep_eq_card _ _ _ fun a b d => a * b + d * φ₄ y₄
    have hbad0 : ∀ (y₄ : ZMod p × ZMod p) (k : ℕ × ℕ × ℕ), 0 ≤ ind (¬ nz (φ₄ y₄)) * (sz L₁ k.1 * sz L₂ k.2.1 * sz L₃ k.2.2) ∧
        0 ≤ ind (sz L₁ k.1 < c) * c * sz L₂ k.2.1 * sz L₃ k.2.2 ∧
        0 ≤ ind (sz L₂ k.2.1 < c) * sz L₁ k.1 * c * sz L₃ k.2.2 ∧
        0 ≤ ind (sz L₃ k.2.2 < c) * sz L₁ k.1 * sz L₂ k.2.1 * c ∧
        0 ≤ (dz L₁ k.1 + sz L₁ k.1 / l) * sz L₂ k.2.1 * sz L₃ k.2.2 ∧
        0 ≤ sz L₁ k.1 * dz L₂ k.2.1 * sz L₃ k.2.2 := fun y₄ k => by
      have := ind_nonneg (¬ nz (φ₄ y₄)); have := ind_nonneg (sz L₁ k.1 < c)
      have := ind_nonneg (sz L₂ k.2.1 < c); have := ind_nonneg (sz L₃ k.2.2 < c)
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> positivity
    obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hbad0 y₄ k
    by_cases hgood : nz (φ₄ y₄) ∧ c ≤ sz L₁ k.1 ∧ c ≤ sz L₂ k.2.1 ∧ c ≤ sz L₃ k.2.2
    · obtain ⟨hu, hs₁, hs₂, hs₃⟩ := hgood
      obtain ⟨u, hu⟩ := (nz_iff_isUnit _).1 hu
      have hunits : ∀ (L : ℕ → Finset (R4 p)) (j : ℕ), c ≤ sz L j → dz L j ≤ 10 * p * T →
          P2 p / l ≤ #(unitsOf (L j)) := by
        intro L j hs hd
        have := card_unitsOf_add (L j)
        have : (#(unitsOf (L j)) : ℝ) + dz L j = sz L j := by
          simp only [dz, sz]; exact_mod_cast this
        linarith
      obtain ⟨G, hG1, hG2, hG3⟩ := piece_good hl (L₁ k.1) (L₂ k.2.1) (L₃ k.2.2) u
        (hunits L₁ _ hs₁ (hd_le L₁ _ hk₁ hD₁)) (card_lvl_le _ _ _)
        (hFH k.1)
        (hunits L₂ _ hs₂ (hd_le L₂ _ hk₂ hD₂)) (card_lvl_le _ _ _)
        (le_trans (by linarith [show 0 ≤ c by positivity]) hs₃) (card_lvl_le _ _ _)
      refine ⟨G, fun z => ⟨(hG1 z).1, ?_⟩, hG2, ?_⟩
      · simp only [R, ← hu]; exact (hG1 z).2
      · simp only [R, ← hu]
        refine hG3.trans ?_
        simp only [bad, sz, dz] at b1 b2 b3 b4 ⊢
        linarith
    · refine ⟨0, fun z => ⟨le_refl _, hR0 z⟩, by simp; positivity, ?_⟩
      simp only [Pi.zero_apply, sub_zero, hRsum]
      have hs0 : 0 ≤ sz L₁ k.1 * sz L₂ k.2.1 * sz L₃ k.2.2 := by positivity
      simp only [not_and_or, not_le] at hgood
      rcases hgood with h | h | h | h
      · have : ind (¬ nz (φ₄ y₄)) = 1 := by simp [ind, h]
        simp only [bad]; rw [this]; linarith
      · have : ind (sz L₁ k.1 < c) = 1 := by simp [ind, h]
        have : sz L₁ k.1 * sz L₂ k.2.1 * sz L₃ k.2.2 ≤ c * sz L₂ k.2.1 * sz L₃ k.2.2 := by
          gcongr
        simp only [bad]; rw [‹ind (sz L₁ k.1 < c) = 1›]; linarith
      · have : ind (sz L₂ k.2.1 < c) = 1 := by simp [ind, h]
        have : sz L₁ k.1 * sz L₂ k.2.1 * sz L₃ k.2.2 ≤ sz L₁ k.1 * c * sz L₃ k.2.2 := by
          gcongr
        simp only [bad]; rw [‹ind (sz L₂ k.2.1 < c) = 1›]; linarith
      · have : ind (sz L₃ k.2.2 < c) = 1 := by simp [ind, h]
        have : sz L₁ k.1 * sz L₂ k.2.1 * sz L₃ k.2.2 ≤ sz L₁ k.1 * sz L₂ k.2.1 * c := by
          gcongr
        simp only [bad]; rw [‹ind (sz L₃ k.2.2 < c) = 1›]; linarith
  choose! G hG using stepB
  -- sizes
  set a₁ : ℝ := (#Q₁ : ℝ)
  set a₂ : ℝ := (#Q₂ : ℝ)
  set a₃ : ℝ := (#Q₃ : ℝ)
  set a₄ : ℝ := (#Q₄ : ℝ)
  have ha₁ : P2 p / Λ ^ 2 ≤ a₁ := hQlow 0 1
  have ha₂ : P2 p / Λ ^ 2 ≤ a₂ := hQlow 2 3
  have ha₃ : P2 p / Λ ^ 2 ≤ a₃ := hQlow 4 5
  have ha₄ : P2 p / Λ ^ 2 ≤ a₄ := hQlow 6 7
  have hs₁ : ∑ k ∈ range 4, sz L₁ k = a₁ := hsum₁
  have hs₂ : ∑ k ∈ range 4, sz L₂ k = a₂ := hsum₂
  have hs₃ : ∑ k ∈ range 4, sz L₃ k = a₃ := hsum₃
  have hd₁ : ∑ k ∈ range 4, dz L₁ k ≤ 10 * p * T := hD₁
  have hd₂ : ∑ k ∈ range 4, dz L₂ k ≤ 10 * p * T := hD₂
  have hsz0 : ∀ L k, 0 ≤ sz L k := fun _ _ => by positivity
  have hdz0 : ∀ L k, 0 ≤ dz L k := fun _ _ => by positivity
  have hN : ∑ y₄ ∈ Q₄, ∑ k ∈ K3, sz L₁ k.1 * sz L₂ k.2.1 * sz L₃ k.2.2 = a₁ * a₂ * a₃ * a₄ := by
    rw [sum_const, sum_K3_mul, hs₁, hs₂, hs₃, nsmul_eq_mul]; ring
  set g : R4 p → ℝ := fun z => ∑ y₄ ∈ Q₄, ∑ k ∈ K3, G y₄ k z
  have hg0 : ∀ z, 0 ≤ g z := fun z =>
    sum_nonneg fun y₄ _ => sum_nonneg fun k hk => ((hG y₄ k hk).1 z).1
  have hbz : ∀ z, (∑ y₄ ∈ Q₄, ∑ k ∈ K3, R y₄ k z) - g z =
      ∑ y₄ ∈ Q₄, ∑ k ∈ K3, (R y₄ k z - G y₄ k z) := by
    intro z; simp only [g]; rw [← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => (sum_sub_distrib _ _).symm
  refine ⟨g, fun z => (∑ y₄ ∈ Q₄, ∑ k ∈ K3, R y₄ k z) - g z, hg0, fun z => ?_, fun z => ?_, ?_, ?_⟩
  · show 0 ≤ (∑ y₄ ∈ Q₄, ∑ k ∈ K3, R y₄ k z) - g z
    rw [hbz]
    exact sum_nonneg fun y₄ _ => sum_nonneg fun k hk => sub_nonneg.2 ((hG y₄ k hk).1 z).2
  · rw [hcnt z]; ring
  · -- the bad mass
    simp_rw [hbz]
    rw [sum_comm]
    have h1 : ∑ y₄ ∈ Q₄, ∑ z, ∑ k ∈ K3, (R y₄ k z - G y₄ k z) ≤ ∑ y₄ ∈ Q₄, ∑ k ∈ K3, bad y₄ k := by
      refine sum_le_sum fun y₄ _ => ?_
      rw [sum_comm]
      exact sum_le_sum fun k hk => (hG y₄ k hk).2.2
    refine h1.trans ?_
    -- the six terms of `bad`
    have T1 : ∑ y₄ ∈ Q₄, ∑ k ∈ K3, ind (¬ nz (φ₄ y₄)) * (sz L₁ k.1 * sz L₂ k.2.1 * sz L₃ k.2.2)
        ≤ 10 * p * T * (a₁ * a₂ * a₃) := by
      simp_rw [← mul_sum]
      rw [sum_K3_mul, hs₁, hs₂, hs₃, ← sum_mul]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have : ∑ y₄ ∈ Q₄, ind (¬ nz (φ₄ y₄)) = #(Q₄.filter fun y => ¬ nz (φ₄ y)) := by
        rw [card_filter]; push_cast; rfl
      rw [this]; exact hD₄
    have hind : ∀ P : Prop, ∀ [Decidable P], ∀ x : ℝ, 0 ≤ x → ind P * x ≤ x := fun P _ x hx => by
      have := ind_le_one P; nlinarith [ind_nonneg P]
    have T2 : ∑ y₄ ∈ Q₄, ∑ k ∈ K3, ind (sz L₁ k.1 < c) * c * sz L₂ k.2.1 * sz L₃ k.2.2 ≤
        a₄ * (4 * c * a₂ * a₃) := by
      calc _ ≤ ∑ y₄ ∈ Q₄, ∑ k ∈ K3, (fun _ => c) k.1 * sz L₂ k.2.1 * sz L₃ k.2.2 :=
            sum_le_sum fun _ _ => sum_le_sum fun k _ => by
              have h := hind (sz L₁ k.1 < c) (c * sz L₂ k.2.1 * sz L₃ k.2.2) (by positivity)
              simpa only [mul_assoc] using h
        _ = a₄ * (4 * c * a₂ * a₃) := by
            rw [sum_const, sum_K3_mul (fun _ => c) (sz L₂) (sz L₃), hs₂, hs₃, nsmul_eq_mul]
            simp only [sum_const, card_range, nsmul_eq_mul]
            change a₄ * _ = _; push_cast; ring
    have T3 : ∑ y₄ ∈ Q₄, ∑ k ∈ K3, ind (sz L₂ k.2.1 < c) * sz L₁ k.1 * c * sz L₃ k.2.2 ≤
        a₄ * (4 * c * a₁ * a₃) := by
      calc _ ≤ ∑ y₄ ∈ Q₄, ∑ k ∈ K3, sz L₁ k.1 * (fun _ => c) k.2.1 * sz L₃ k.2.2 :=
            sum_le_sum fun _ _ => sum_le_sum fun k _ => by
              have h := hind (sz L₂ k.2.1 < c) (sz L₁ k.1 * c * sz L₃ k.2.2) (by positivity)
              simpa only [mul_assoc] using h
        _ = a₄ * (4 * c * a₁ * a₃) := by
            rw [sum_const, sum_K3_mul (sz L₁) (fun _ => c) (sz L₃), hs₁, hs₃, nsmul_eq_mul]
            simp only [sum_const, card_range, nsmul_eq_mul]
            change a₄ * _ = _; push_cast; ring
    have T4 : ∑ y₄ ∈ Q₄, ∑ k ∈ K3, ind (sz L₃ k.2.2 < c) * sz L₁ k.1 * sz L₂ k.2.1 * c ≤
        a₄ * (4 * c * a₁ * a₂) := by
      calc _ ≤ ∑ y₄ ∈ Q₄, ∑ k ∈ K3, sz L₁ k.1 * sz L₂ k.2.1 * (fun _ => c) k.2.2 :=
            sum_le_sum fun _ _ => sum_le_sum fun k _ => by
              have h := hind (sz L₃ k.2.2 < c) (sz L₁ k.1 * sz L₂ k.2.1 * c) (by positivity)
              simpa only [mul_assoc] using h
        _ = a₄ * (4 * c * a₁ * a₂) := by
            rw [sum_const, sum_K3_mul (sz L₁) (sz L₂) (fun _ => c), hs₁, hs₂, nsmul_eq_mul]
            simp only [sum_const, card_range, nsmul_eq_mul]
            change a₄ * _ = _; push_cast; ring
    have T5 : ∑ y₄ ∈ Q₄, ∑ k ∈ K3, (dz L₁ k.1 + sz L₁ k.1 / l) * sz L₂ k.2.1 * sz L₃ k.2.2 ≤
        a₄ * ((10 * p * T + a₁ / l) * a₂ * a₃) := by
      rw [sum_const, sum_K3_mul (fun k => dz L₁ k + sz L₁ k / l), hs₂, hs₃, nsmul_eq_mul,
        sum_add_distrib, ← sum_div, hs₁]
      gcongr
    have T6 : ∑ y₄ ∈ Q₄, ∑ k ∈ K3, sz L₁ k.1 * dz L₂ k.2.1 * sz L₃ k.2.2 ≤
        a₄ * (a₁ * (10 * p * T) * a₃) := by
      rw [sum_const, sum_K3_mul, hs₁, hs₃, nsmul_eq_mul]
      gcongr
    have hsplit : ∑ y₄ ∈ Q₄, ∑ k ∈ K3, bad y₄ k =
        (∑ y₄ ∈ Q₄, ∑ k ∈ K3, ind (¬ nz (φ₄ y₄)) * (sz L₁ k.1 * sz L₂ k.2.1 * sz L₃ k.2.2)) +
        (∑ y₄ ∈ Q₄, ∑ k ∈ K3, ind (sz L₁ k.1 < c) * c * sz L₂ k.2.1 * sz L₃ k.2.2) +
        (∑ y₄ ∈ Q₄, ∑ k ∈ K3, ind (sz L₂ k.2.1 < c) * sz L₁ k.1 * c * sz L₃ k.2.2) +
        (∑ y₄ ∈ Q₄, ∑ k ∈ K3, ind (sz L₃ k.2.2 < c) * sz L₁ k.1 * sz L₂ k.2.1 * c) +
        (∑ y₄ ∈ Q₄, ∑ k ∈ K3, (dz L₁ k.1 + sz L₁ k.1 / l) * sz L₂ k.2.1 * sz L₃ k.2.2) +
        (∑ y₄ ∈ Q₄, ∑ k ∈ K3, sz L₁ k.1 * dz L₂ k.2.1 * sz L₃ k.2.2) := by
      simp only [bad, sum_add_distrib]
    rw [hsplit]
    -- comparison with `N`
    have e1 : ∀ a : ℝ, P2 p / Λ ^ 2 ≤ a → 10 * (p : ℝ) * T ≤ 10 * T * Λ ^ 2 / p * a := by
      intro a ha
      have : P2 p ≤ Λ ^ 2 * a := by rwa [div_le_iff₀ (by positivity), mul_comm] at ha
      rw [div_mul_eq_mul_div, le_div_iff₀ hp0]
      have hT0 : (0 : ℝ) ≤ T := by positivity
      unfold P2 at this; nlinarith
    have e2 : ∀ a : ℝ, P2 p / Λ ^ 2 ≤ a → 4 * c ≤ 4 / Λ * a := by
      intro a ha
      have : c = P2 p / Λ ^ 2 / Λ := by simp only [c]; field_simp
      rw [this, div_mul_eq_mul_div, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ha hΛ0.le) (by norm_num)
    have hpos : 0 ≤ a₁ ∧ 0 ≤ a₂ ∧ 0 ≤ a₃ ∧ 0 ≤ a₄ := ⟨by positivity, by positivity,
      by positivity, by positivity⟩
    obtain ⟨p1, p2, p3, p4⟩ := hpos
    have E1 := mul_le_mul_of_nonneg_right (e1 a₄ ha₄) (by positivity : 0 ≤ a₁ * a₂ * a₃)
    have E2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (e2 a₁ ha₁)
      (by positivity : 0 ≤ a₂ * a₃)) p4
    have E3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (e2 a₂ ha₂)
      (by positivity : 0 ≤ a₁ * a₃)) p4
    have E4 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (e2 a₃ ha₃)
      (by positivity : 0 ≤ a₁ * a₂)) p4
    have E5 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (e1 a₁ ha₁)
      (by positivity : 0 ≤ a₂ * a₃)) p4
    have E6 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (e1 a₂ ha₂)
      (by positivity : 0 ≤ a₁ * a₃)) p4
    have : a₄ * ((10 * p * T + a₁ / l) * a₂ * a₃) =
        a₄ * (10 * p * T * (a₂ * a₃)) + a₁ * a₂ * a₃ * a₄ / l := by ring
    have : a₄ * (a₁ * (10 * p * T) * a₃) = a₄ * (10 * p * T * (a₁ * a₃)) := by ring
    have : a₄ * (4 * c * a₂ * a₃) = a₄ * (4 * c * (a₂ * a₃)) := by ring
    have : a₄ * (4 * c * a₁ * a₃) = a₄ * (4 * c * (a₁ * a₃)) := by ring
    have : a₄ * (4 * c * a₁ * a₂) = a₄ * (4 * c * (a₁ * a₂)) := by ring
    have hgoal : (30 * T * Λ ^ 2 / p + 12 / Λ + 1 / l) * (a₁ * a₂ * a₃ * a₄) =
        10 * T * Λ ^ 2 / p * a₄ * (a₁ * a₂ * a₃) + a₄ * (4 / Λ * a₁ * (a₂ * a₃)) +
        a₄ * (4 / Λ * a₂ * (a₁ * a₃)) + a₄ * (4 / Λ * a₃ * (a₁ * a₂)) +
        a₄ * (10 * T * Λ ^ 2 / p * a₁ * (a₂ * a₃)) + a₁ * a₂ * a₃ * a₄ / l +
        a₄ * (10 * T * Λ ^ 2 / p * a₂ * (a₁ * a₃)) := by ring
    rw [hgoal]
    linarith
  · -- the collision bound
    have hQ : 0 < P2 p * l ^ 12 := by positivity
    set q := Real.sqrt (P2 p * l ^ 12)
    have hq : 0 < q := Real.sqrt_pos.2 hQ
    have hq2 : q ^ 2 = P2 p * l ^ 12 := Real.sq_sqrt hQ.le
    have hgj : ∀ z, g z = ∑ j ∈ Q₄ ×ˢ K3, G j.1 j.2 z := fun z => by
      exact (sum_product Q₄ K3 (fun j => G j.1 j.2 z)).symm
    simp_rw [hgj]
    have := sum_sq_sum_le univ (Q₄ ×ˢ K3) (fun j z => G j.1 j.2 z)
      (fun j => sz L₁ j.2.1 * sz L₂ j.2.2.1 * sz L₃ j.2.2.2 / q) (fun _ _ => by positivity)
      fun j hj => by
        rw [div_pow, hq2, le_div_iff₀ hQ]
        exact (hG j.1 j.2 (mem_product.1 hj).2).2.1
    rw [← sum_div, sum_product, hN, div_pow, hq2, le_div_iff₀ hQ] at this
    exact this

end Assembly

end NMExt
