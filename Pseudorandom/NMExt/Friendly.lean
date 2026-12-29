/-
Part of the proof of (L1): plus-friendly and times-friendly sets, Lemmas 11.2.16 and 11.2.18
of Chattopadhyay's thesis (2016), with explicit exponents. The Balog–Szemerédi–Gowers theorem is
the one proved for (T1) (`Cnmc.Explicit.BSG.bsg`).
-/
import Mathlib
import CnmcLean.Explicit.BSG
import Pseudorandom.NMExt.Enc

open Finset
open scoped Pointwise Combinatorics.Additive

namespace NMExt

open SumProduct4

section Poly

/-- `g` is bounded by a polynomial for arguments at least `1`. -/
def PolyBd (g : ℝ → ℝ) : Prop :=
  ∃ C : ℝ, ∃ D : ℕ, 0 ≤ C ∧ ∀ L : ℝ, 1 ≤ L → 0 ≤ g L ∧ g L ≤ C * L ^ D

lemma PolyBd.const {c : ℝ} (hc : 0 ≤ c) : PolyBd fun _ => c :=
  ⟨c, 0, hc, fun _ _ => ⟨hc, by simp⟩⟩

lemma PolyBd.id : PolyBd fun L => L :=
  ⟨1, 1, zero_le_one, fun L hL => ⟨by linarith, by simp⟩⟩

lemma PolyBd.add {f g : ℝ → ℝ} (hf : PolyBd f) (hg : PolyBd g) : PolyBd fun L => f L + g L := by
  obtain ⟨C₁, D₁, hC₁, h₁⟩ := hf
  obtain ⟨C₂, D₂, hC₂, h₂⟩ := hg
  refine ⟨C₁ + C₂, D₁ + D₂, by linarith, fun L hL => ⟨add_nonneg (h₁ L hL).1 (h₂ L hL).1, ?_⟩⟩
  have e₁ : L ^ D₁ ≤ L ^ (D₁ + D₂) := pow_le_pow_right₀ hL (by omega)
  have e₂ : L ^ D₂ ≤ L ^ (D₁ + D₂) := pow_le_pow_right₀ hL (by omega)
  nlinarith [(h₁ L hL).2, (h₂ L hL).2]

lemma PolyBd.mul {f g : ℝ → ℝ} (hf : PolyBd f) (hg : PolyBd g) : PolyBd fun L => f L * g L := by
  obtain ⟨C₁, D₁, hC₁, h₁⟩ := hf
  obtain ⟨C₂, D₂, hC₂, h₂⟩ := hg
  refine ⟨C₁ * C₂, D₁ + D₂, mul_nonneg hC₁ hC₂, fun L hL =>
    ⟨mul_nonneg (h₁ L hL).1 (h₂ L hL).1, ?_⟩⟩
  rw [pow_add]
  calc f L * g L ≤ (C₁ * L ^ D₁) * (C₂ * L ^ D₂) :=
        mul_le_mul (h₁ L hL).2 (h₂ L hL).2 (h₂ L hL).1 (by positivity)
    _ = _ := by ring

lemma PolyBd.pow {f : ℝ → ℝ} (hf : PolyBd f) (n : ℕ) : PolyBd fun L => f L ^ n := by
  induction n with
  | zero => simpa using PolyBd.const zero_le_one
  | succ n ih => simpa [pow_succ] using ih.mul hf

lemma PolyBd.iterBound (j : ℕ) : PolyBd fun L => SumProduct4.iterBound L j := by
  induction j with
  | zero => simpa [SumProduct4.iterBound] using PolyBd.id
  | succ j ih =>
    simp only [SumProduct4.iterBound]
    exact ((PolyBd.const (by norm_num : (0 : ℝ) ≤ 8)).mul (PolyBd.id.pow 6)).mul (PolyBd.id.add ih)

lemma PolyBd.ktBound (k : ℕ) : PolyBd fun L => SumProduct4.ktBound L k := by
  unfold SumProduct4.ktBound
  exact ((((PolyBd.const (by norm_num : (0 : ℝ) ≤ 8)).mul (PolyBd.id.pow _)).mul
    (PolyBd.iterBound _)).pow _ |>.mul (PolyBd.id.pow k)).mul
    ((PolyBd.const (by norm_num : (0 : ℝ) ≤ 2)).mul PolyBd.id)

lemma PolyBd.spBound : PolyBd spBound := by
  unfold NMExt.spBound
  exact ((((PolyBd.const (by norm_num : (0 : ℝ) ≤ 2)).mul (PolyBd.ktBound _)).add
    (PolyBd.const zero_le_one)).pow _).mul (PolyBd.ktBound _)

end Poly

section BSG

lemma energy_ofAdd {G : Type*} [AddGroup G] [DecidableEq G] (A B : Finset G) :
    Eₘ[A.map Multiplicative.ofAdd.toEmbedding, B.map Multiplicative.ofAdd.toEmbedding] = E[A, B] := by
  unfold mulEnergy addEnergy
  refine card_nbij' (fun x => ((x.1.1.toAdd, x.1.2.toAdd), (x.2.1.toAdd, x.2.2.toAdd)))
    (fun x => ((Multiplicative.ofAdd x.1.1, Multiplicative.ofAdd x.1.2),
      (Multiplicative.ofAdd x.2.1, Multiplicative.ofAdd x.2.2))) ?_ ?_ ?_ ?_
  · rintro ⟨⟨a, b⟩, c, d⟩ h
    simp only [coe_filter, mem_product, mem_map, Equiv.coe_toEmbedding, Set.mem_ofPred_eq] at h ⊢
    obtain ⟨⟨⟨⟨a', ha, rfl⟩, ⟨b', hb, rfl⟩⟩, ⟨c', hc, rfl⟩, ⟨d', hd, rfl⟩⟩, h⟩ := h
    exact ⟨⟨⟨ha, hb⟩, hc, hd⟩, by simpa using congrArg Multiplicative.toAdd h⟩
  · rintro ⟨⟨a, b⟩, c, d⟩ h
    simp only [coe_filter, mem_product, mem_map, Equiv.coe_toEmbedding, Set.mem_ofPred_eq] at h ⊢
    obtain ⟨⟨⟨ha, hb⟩, hc, hd⟩, h⟩ := h
    exact ⟨⟨⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩⟩, ⟨c, hc, rfl⟩, ⟨d, hd, rfl⟩⟩, by
      simpa using congrArg Multiplicative.ofAdd h⟩
  · intro x _; rfl
  · intro x _; rfl

lemma map_toAdd_mul {G : Type*} [AddGroup G] [DecidableEq G] (A B : Finset (Multiplicative G)) :
    (A * B).map Multiplicative.toAdd.toEmbedding =
      A.map Multiplicative.toAdd.toEmbedding + B.map Multiplicative.toAdd.toEmbedding := by
  ext x
  simp only [mem_map, mem_mul, mem_add, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
    exact ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
    exact ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩

/-- The Balog–Szemerédi–Gowers theorem in an additive group. -/
theorem add_bsg {G : Type*} [AddGroup G] [DecidableEq G] {A B : Finset G} {K s : ℝ} (hK : 1 ≤ K)
    (hA : A.Nonempty) (hB : B.Nonempty) (hs : 0 < s) (hsq : s ^ 2 = #A * #B)
    (hE : s ^ 3 / K ≤ (E[A, B] : ℝ)) :
    ∃ A₁ ⊆ A, ∃ B₁ ⊆ B, (#A : ℝ) ≤ 16 * K * #A₁ ∧ (#B : ℝ) ≤ 8 * K * #B₁ ∧
      (#(A₁ + B₁) : ℝ) ≤ 2 ^ 20 * K ^ 8 * s := by
  obtain ⟨A₁, h1, B₁, h2, h3, h4, h5⟩ := Cnmc.Explicit.BSG.bsg (G := Multiplicative G)
    (A := A.map Multiplicative.ofAdd.toEmbedding) (B := B.map Multiplicative.ofAdd.toEmbedding) hK
    (by simpa using hA) (by simpa using hB) hs (by simpa using hsq) (by rwa [energy_ofAdd])
  refine ⟨A₁.map Multiplicative.toAdd.toEmbedding, ?_, B₁.map Multiplicative.toAdd.toEmbedding, ?_,
    ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_map.1 hx
    obtain ⟨z, hz, rfl⟩ := mem_map.1 (h1 hy); simpa using hz
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_map.1 hx
    obtain ⟨z, hz, rfl⟩ := mem_map.1 (h2 hy); simpa using hz
  · simpa using h3
  · simpa using h4
  · rw [← map_toAdd_mul, card_map]; exact h5

end BSG

variable {p : ℕ} [Fact p.Prime]

/-- `P2 = p^2`, the size scale of the sets below. -/
noncomputable abbrev P2 (p : ℕ) : ℝ := (p : ℝ) ^ 2

/-- **Plus-friendly** (conclusion of Lemma 11.2.16): `cp(A + C) ≤ 1 / (p^2 l^12)` for every
`C` with `p^2 / l ≤ |C| ≤ p^2`, written with the additive energy. -/
def PF (l : ℝ) (A : Finset (R4 p)) : Prop :=
  ∀ C : Finset (R4 p), P2 p / l ≤ #C → (#C : ℝ) ≤ P2 p →
    (E[A, C] : ℝ) * (P2 p * l ^ 12) ≤ (#A : ℝ) ^ 2 * #C ^ 2

/-- **Times-friendly** (conclusion of Lemma 11.2.17), for sets of units. -/
def TF (l : ℝ) (A : Finset (R4 p)ˣ) : Prop :=
  ∀ C : Finset (R4 p)ˣ, P2 p / l ≤ #C → (#C : ℝ) ≤ P2 p →
    (Eₘ[A, C] : ℝ) * (P2 p * l ^ 12) ≤ (#A : ℝ) ^ 2 * #C ^ 2

/-- The sum-product hypothesis: subsets of size at least `p^2 / l^a` grow by more than `l^b`
under addition or multiplication. -/
def FH (l : ℝ) (a b : ℕ) (A : Finset (R4 p)ˣ) : Prop :=
  ∀ A₀ ⊆ A, P2 p / l ^ a ≤ #A₀ →
    ¬ ((#(toR A₀ + toR A₀) : ℝ) ≤ l ^ b * #A₀ ∧ (#(A₀ * A₀) : ℝ) ≤ l ^ b * #A₀)

lemma FH.mono {l : ℝ} {a b : ℕ} {A B : Finset (R4 p)ˣ} (h : FH l a b A) (hB : B ⊆ A) : FH l a b B :=
  fun A₀ hA₀ => h A₀ (hA₀.trans hB)

lemma TF.empty (l : ℝ) : TF l (∅ : Finset (R4 p)ˣ) := fun C _ _ => by simp

section L2

/-- The triangle inequality in `ℓ²`, for two functions. -/
lemma sum_sq_add_le {ι : Type*} (s : Finset ι) (f g : ι → ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hf : ∑ i ∈ s, f i ^ 2 ≤ a ^ 2) (hg : ∑ i ∈ s, g i ^ 2 ≤ b ^ 2) :
    ∑ i ∈ s, (f i + g i) ^ 2 ≤ (a + b) ^ 2 := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s f g
  have hw : ∑ i ∈ s, f i * g i ≤ a * b := by
    have h1 : (∑ i ∈ s, f i * g i) ^ 2 ≤ (a * b) ^ 2 := by
      rw [mul_pow]
      exact hcs.trans (mul_le_mul hf hg (sum_nonneg fun i _ => sq_nonneg _) (sq_nonneg _))
    exact abs_le_of_sq_le_sq' h1 (mul_nonneg ha hb) |>.2
  have : ∑ i ∈ s, (f i + g i) ^ 2 =
      ∑ i ∈ s, f i ^ 2 + 2 * ∑ i ∈ s, f i * g i + ∑ i ∈ s, g i ^ 2 := by
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [this]; nlinarith

/-- The triangle inequality in `ℓ²`, for a finite family of functions. -/
lemma sum_sq_sum_le {ι κ : Type*} (s : Finset ι) (t : Finset κ) (f : κ → ι → ℝ) (a : κ → ℝ)
    (ha : ∀ k ∈ t, 0 ≤ a k) (hf : ∀ k ∈ t, ∑ i ∈ s, f k i ^ 2 ≤ a k ^ 2) :
    ∑ i ∈ s, (∑ k ∈ t, f k i) ^ 2 ≤ (∑ k ∈ t, a k) ^ 2 := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert k t hk ih =>
    simp only [sum_insert hk]
    refine sum_sq_add_le s _ _ (ha k (mem_insert_self _ _))
      (sum_nonneg fun j hj => ha j (mem_insert_of_mem hj)) (hf k (mem_insert_self _ _)) ?_
    exact ih (fun j hj => ha j (mem_insert_of_mem hj)) (fun j hj => hf j (mem_insert_of_mem hj))

end L2

section PlusFriendly

/-- The representation function of `A + C`. -/
lemma addEnergy_eq_sum_rep (A C : Finset (R4 p)) :
    (E[A, C] : ℝ) = ∑ z, ((#((A ×ˢ C).filter fun xy => xy.1 + xy.2 = z) : ℕ) : ℝ) ^ 2 := by
  rw [addEnergy_eq_sum_sq]; push_cast; rfl

/-- Unions of disjoint plus-friendly sets are plus-friendly (proof of Lemma 11.2.18). -/
lemma PF.union {l : ℝ} (hl : 1 ≤ l) {X Y : Finset (R4 p)} (hX : PF l X) (hY : PF l Y)
    (hXY : Disjoint X Y) : PF l (X ∪ Y) := by
  intro C hC hCle
  have hQ : 0 < P2 p * l ^ 12 := by
    have : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    positivity
  set q := Real.sqrt (P2 p * l ^ 12)
  have hq : 0 < q := Real.sqrt_pos.2 hQ
  have hq2 : q ^ 2 = P2 p * l ^ 12 := Real.sq_sqrt hQ.le
  have bound : ∀ Z : Finset (R4 p), PF l Z →
      ∑ z, ((#((Z ×ˢ C).filter fun xy => xy.1 + xy.2 = z) : ℕ) : ℝ) ^ 2 ≤ (#Z * #C / q) ^ 2 := by
    intro Z hZ
    rw [← addEnergy_eq_sum_rep, div_pow, hq2, le_div_iff₀ hQ, mul_pow]
    exact hZ C hC hCle
  have hsplit : ∀ z, ((#(((X ∪ Y) ×ˢ C).filter fun xy => xy.1 + xy.2 = z) : ℕ) : ℝ) =
      (#((X ×ˢ C).filter fun xy => xy.1 + xy.2 = z) : ℕ) +
        (#((Y ×ˢ C).filter fun xy => xy.1 + xy.2 = z) : ℕ) := by
    intro z
    rw [union_product, filter_union, card_union_of_disjoint]
    · push_cast; rfl
    · exact disjoint_filter_filter (disjoint_product.2 (Or.inl hXY))
  have := sum_sq_add_le univ _ _ (by positivity) (by positivity) (bound X hX) (bound Y hY)
  simp_rw [← hsplit] at this
  rw [← addEnergy_eq_sum_rep] at this
  rw [card_union_of_disjoint hXY]
  have e : ((#X : ℝ) * #C / q + #Y * #C / q) ^ 2 = ((#X + #Y) : ℝ) ^ 2 * #C ^ 2 / q ^ 2 := by
    field_simp
  rw [e, hq2, le_div_iff₀ hQ] at this
  push_cast; linarith

/-- **Lemma 11.2.16**, with explicit exponents: a set `A` of units with `|A B| ≤ l^113 p^2` for
some `B` (both of size at least `p^2 / l^113`), all of whose subsets of size at least
`p^2 / l^183` grow by more than `l^1357`, is plus-friendly. -/
theorem plus_friendly {l : ℝ} (hl : 2 ^ 47 ≤ l) (A B : Finset (R4 p)ˣ)
    (hA : P2 p / l ^ 113 ≤ #A) (hAle : (#A : ℝ) ≤ P2 p) (hB : P2 p / l ^ 113 ≤ #B)
    (hAB : (#(A * B) : ℝ) ≤ l ^ 113 * P2 p) (hFH : FH l 183 1357 A) : PF l (toR A) := by
  intro C hC hCle
  by_contra hlt; rw [not_le] at hlt
  have hl1 : 1 ≤ l := le_trans (by norm_num) hl
  have hl0 : 0 < l := by linarith
  have hl16 : 16 ≤ l := le_trans (by norm_num) hl
  have hP : 0 < P2 p := by
    have : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    positivity
  rw [card_toR] at hlt
  set a : ℝ := (#A : ℝ)
  set c : ℝ := (#C : ℝ)
  have ha : 0 < a := lt_of_lt_of_le (by positivity) hA
  have hc : 0 < c := lt_of_lt_of_le (by positivity) hC
  -- the parameter `s = √(|A||C|)`
  set s := Real.sqrt (a * c)
  have hs0 : 0 < s := Real.sqrt_pos.2 (mul_pos ha hc)
  have hs2 : s ^ 2 = a * c := Real.sq_sqrt (mul_pos ha hc).le
  have hsle : s ≤ P2 p := by
    have : s ^ 2 ≤ P2 p ^ 2 := by rw [hs2, sq]; exact mul_le_mul hAle hCle hc.le hP.le
    exact (pow_le_pow_iff_left₀ hs0.le hP.le (by norm_num)).1 this
  have hslow : P2 p / l ^ 57 ≤ s := by
    have h1 : (P2 p / l ^ 57) ^ 2 ≤ s ^ 2 := by
      rw [hs2]
      have e : (P2 p / l ^ 57) ^ 2 = (P2 p / l ^ 113) * (P2 p / l) := by
        field_simp
      rw [e]; exact mul_le_mul hA hC (by positivity) ha.le
    exact (pow_le_pow_iff_left₀ (by positivity) hs0.le (by norm_num)).1 h1
  have hE : s ^ 3 / l ^ 69 ≤ (E[toR A, C] : ℝ) := by
    have h1 : s ^ 3 / l ^ 69 * (P2 p * l ^ 12) ≤ (E[toR A, C] : ℝ) * (P2 p * l ^ 12) := by
      calc s ^ 3 / l ^ 69 * (P2 p * l ^ 12) = s ^ 3 * (P2 p / l ^ 57) := by
            field_simp
        _ ≤ s ^ 3 * s := mul_le_mul_of_nonneg_left hslow (by positivity)
        _ = a ^ 2 * c ^ 2 := by rw [show s ^ 3 * s = (s ^ 2) ^ 2 by ring, hs2]; ring
        _ ≤ _ := hlt.le
    exact le_of_mul_le_mul_right h1 (by positivity)
  have hAne : (toR A).Nonempty := by
    have : (0 : ℝ) < #A := ha
    rw [← card_pos, card_toR]; exact_mod_cast this
  have hCne : C.Nonempty := by
    have : (0 : ℝ) < #C := hc
    rw [← card_pos]; exact_mod_cast this
  obtain ⟨A₁, hA₁, C₁, hC₁, h3, h4, h5⟩ := add_bsg (K := l ^ 69) (one_le_pow₀ hl1) hAne hCne hs0
    (by rw [hs2, card_toR]) hE
  rw [card_toR] at h3
  -- the units in `A₁`
  set A₀ := A.filter fun x : (R4 p)ˣ => (x : R4 p) ∈ A₁
  have htoR : toR A₀ = A₁ := by
    ext x; constructor
    · intro hx; obtain ⟨y, hy, rfl⟩ := mem_image.1 hx; exact (mem_filter.1 hy).2
    · intro hx
      obtain ⟨y, hy, rfl⟩ := mem_image.1 (hA₁ hx)
      exact mem_image_of_mem _ (mem_filter.2 ⟨hy, hx⟩)
  have hA₀card : (#A₀ : ℝ) = #A₁ := by rw [← htoR, card_toR]
  set a₁ : ℝ := (#A₁ : ℝ)
  set c₁ : ℝ := (#C₁ : ℝ)
  have hPa₁ : P2 p ≤ 16 * l ^ 182 * a₁ := by
    have : P2 p ≤ l ^ 113 * a := by rwa [div_le_iff₀ (by positivity), mul_comm] at hA
    calc P2 p ≤ l ^ 113 * a := this
      _ ≤ l ^ 113 * (16 * l ^ 69 * a₁) := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = 16 * l ^ 182 * a₁ := by ring
  have ha₁ : 0 < a₁ := by
    by_contra h; rw [not_lt] at h
    have : 16 * l ^ 182 * a₁ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) h
    linarith
  have hPc₁ : P2 p ≤ 8 * l ^ 70 * c₁ := by
    have : P2 p ≤ l * c := by rwa [div_le_iff₀ hl0, mul_comm] at hC
    calc P2 p ≤ l * c := this
      _ ≤ l * (8 * l ^ 69 * c₁) := mul_le_mul_of_nonneg_left h4 hl0.le
      _ = 8 * l ^ 70 * c₁ := by ring
  have hc₁ : 0 < c₁ := by
    by_contra h; rw [not_lt] at h
    have : 8 * l ^ 70 * c₁ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) h
    linarith
  refine hFH A₀ (filter_subset _ _) ?_ ⟨?_, ?_⟩
  · -- `A₀` is large
    rw [hA₀card, div_le_iff₀ (by positivity)]
    calc P2 p ≤ 16 * l ^ 182 * a₁ := hPa₁
      _ ≤ l * l ^ 182 * a₁ := by gcongr
      _ = a₁ * l ^ 183 := by ring
  · -- additive growth, by Plünnecke–Ruzsa from `|A₁ + C₁|`
    rw [htoR, hA₀card]
    have hC₁ne : C₁.Nonempty := by
      have : (0 : ℝ) < #C₁ := hc₁
      rw [← card_pos]; exact_mod_cast this
    have hPR := pluennecke_ruzsa_inequality_nsmul_add hC₁ne A₁ 2
    have hPR' : (#(A₁ + A₁) : ℝ) * c₁ ≤ (#(A₁ + C₁) : ℝ) ^ 2 := by
      have := (NNRat.cast_le (K := ℝ)).2 hPR
      push_cast at this
      rw [two_nsmul, add_comm C₁ A₁] at this
      rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at this
      nlinarith
    have h5' : (#(A₁ + C₁) : ℝ) ≤ 2 ^ 20 * l ^ 552 * P2 p := by
      calc (#(A₁ + C₁) : ℝ) ≤ 2 ^ 20 * (l ^ 69) ^ 8 * s := h5
        _ ≤ 2 ^ 20 * (l ^ 69) ^ 8 * P2 p := by gcongr
        _ = 2 ^ 20 * l ^ 552 * P2 p := by ring
    have key : (#(A₁ + A₁) : ℝ) * c₁ ≤ (2 ^ 20 * l ^ 552 * P2 p) ^ 2 :=
      hPR'.trans (pow_le_pow_left₀ (by positivity) h5' 2)
    -- `|A₁ + A₁| ≤ 2^43 l^1174 p^2`
    have key2 : (#(A₁ + A₁) : ℝ) ≤ 2 ^ 43 * l ^ 1174 * P2 p := by
      have : (#(A₁ + A₁) : ℝ) * P2 p ≤ (2 ^ 20 * l ^ 552 * P2 p) ^ 2 * (8 * l ^ 70) := by
        calc (#(A₁ + A₁) : ℝ) * P2 p ≤ (#(A₁ + A₁) : ℝ) * (8 * l ^ 70 * c₁) :=
              mul_le_mul_of_nonneg_left hPc₁ (by positivity)
          _ = (#(A₁ + A₁) * c₁) * (8 * l ^ 70) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right key (by positivity)
      have e : (2 ^ 20 * l ^ 552 * P2 p) ^ 2 * (8 * l ^ 70) = (2 ^ 43 * l ^ 1174 * P2 p) * P2 p := by
        ring
      rw [e] at this; exact le_of_mul_le_mul_right this hP
    calc (#(A₁ + A₁) : ℝ) ≤ 2 ^ 43 * l ^ 1174 * P2 p := key2
      _ ≤ 2 ^ 43 * l ^ 1174 * (16 * l ^ 182 * a₁) := by gcongr
      _ = 2 ^ 47 * l ^ 1356 * a₁ := by ring
      _ ≤ l * l ^ 1356 * a₁ := by gcongr
      _ = l ^ 1357 * a₁ := by ring
  · -- multiplicative growth, by Plünnecke–Ruzsa from `|A B|`
    have hb : 0 < (#B : ℝ) := lt_of_lt_of_le (by positivity) hB
    have hBne : B.Nonempty := by rw [← card_pos]; exact_mod_cast hb
    have hPR := pluennecke_ruzsa_inequality_pow_mul hBne A 2
    have hPR' : (#(A * A) : ℝ) * #B ≤ (#(A * B) : ℝ) ^ 2 := by
      have := (NNRat.cast_le (K := ℝ)).2 hPR
      push_cast at this
      rw [sq A, mul_comm B A] at this
      rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at this
      nlinarith
    have hsub : (#(A₀ * A₀) : ℝ) ≤ #(A * A) := by
      exact_mod_cast card_le_card (mul_subset_mul (filter_subset _ _) (filter_subset _ _))
    have hBl : P2 p ≤ l ^ 113 * #B := by rwa [div_le_iff₀ (by positivity), mul_comm] at hB
    have key : (#(A * A) : ℝ) ≤ l ^ 339 * P2 p := by
      have : (#(A * A) : ℝ) * P2 p ≤ (l ^ 113 * P2 p) ^ 2 * l ^ 113 := by
        calc (#(A * A) : ℝ) * P2 p ≤ #(A * A) * (l ^ 113 * #B) :=
              mul_le_mul_of_nonneg_left hBl (by positivity)
          _ = (#(A * A) * #B) * l ^ 113 := by ring
          _ ≤ (#(A * B) : ℝ) ^ 2 * l ^ 113 := mul_le_mul_of_nonneg_right hPR' (by positivity)
          _ ≤ _ := by gcongr
      have e : (l ^ 113 * P2 p) ^ 2 * l ^ 113 = (l ^ 339 * P2 p) * P2 p := by ring
      rw [e] at this; exact le_of_mul_le_mul_right this hP
    rw [hA₀card]
    calc (#(A₀ * A₀) : ℝ) ≤ l ^ 339 * P2 p := hsub.trans key
      _ ≤ l ^ 339 * (16 * l ^ 182 * a₁) := by gcongr
      _ = 16 * l ^ 521 * a₁ := by ring
      _ ≤ l ^ 836 * l ^ 521 * a₁ := by
          gcongr
          calc (16 : ℝ) ≤ l := hl16
            _ = l ^ 1 := (pow_one l).symm
            _ ≤ l ^ 836 := pow_le_pow_right₀ hl1 (by norm_num)
      _ = l ^ 1357 * a₁ := by ring

lemma PF.empty (l : ℝ) : PF l (∅ : Finset (R4 p)) := fun C _ _ => by simp

lemma toR_union (X Y : Finset (R4 p)ˣ) : toR (X ∪ Y) = toR X ∪ toR Y := image_union _ _

lemma disjoint_toR {X Y : Finset (R4 p)ˣ} (h : Disjoint X Y) : Disjoint (toR X) (toR Y) :=
  (disjoint_image Units.val_injective).2 h

/-- **Lemma 11.2.18**, with explicit exponents: a set `A₁` of units of size between `p^2 / l` and
`p^2`, all of whose subsets of size at least `p^2 / l^183` grow by more than `l^1357`, is the
disjoint union of a plus-friendly set, a times-friendly set and a set of size at most
`|A₁| / l`. -/
theorem decomposition {l : ℝ} (hl : 2 ^ 47 ≤ l) (A₁ : Finset (R4 p)ˣ) (hA1 : P2 p / l ≤ #A₁)
    (hA1le : (#A₁ : ℝ) ≤ P2 p) (hFH : FH l 183 1357 A₁) :
    ∃ Ap At : Finset (R4 p)ˣ, Ap ⊆ A₁ ∧ At ⊆ A₁ ∧ Disjoint Ap At ∧
      (#A₁ : ℝ) ≤ #Ap + #At + #A₁ / l ∧ PF l (toR Ap) ∧ TF l At := by
  have hl1 : 1 ≤ l := le_trans (by norm_num) hl
  have hl0 : 0 < l := by linarith
  have hl16 : 16 ≤ l := le_trans (by norm_num) hl
  have hP : 0 < P2 p := by
    have : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    positivity
  have hA1n : (0 : ℝ) ≤ #A₁ / l := by positivity
  -- the iteration, by strong induction on the size of the remaining set `Ax`
  have key : ∀ n : ℕ, ∀ Ap Ax : Finset (R4 p)ˣ, #Ax = n → Ap ⊆ A₁ → Ax ⊆ A₁ → Disjoint Ap Ax →
      #Ap + #Ax = #A₁ → PF l (toR Ap) →
      ∃ Ap At : Finset (R4 p)ˣ, Ap ⊆ A₁ ∧ At ⊆ A₁ ∧ Disjoint Ap At ∧
        (#A₁ : ℝ) ≤ #Ap + #At + #A₁ / l ∧ PF l (toR Ap) ∧ TF l At := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro Ap Ax hn hAp hAx hdis hsum hPF
    have hsumR : (#A₁ : ℝ) = #Ap + #Ax := by exact_mod_cast hsum.symm
    by_cases hT : TF l Ax
    · exact ⟨Ap, Ax, hAp, hAx, hdis, by linarith, hPF, hT⟩
    by_cases hs : (#Ax : ℝ) ≤ #A₁ / l
    · exact ⟨Ap, ∅, hAp, empty_subset _, disjoint_empty_right _, by simp; linarith, hPF,
        TF.empty l⟩
    rw [not_le] at hs
    simp only [TF, not_forall, not_le] at hT
    obtain ⟨C, hC, hCle, hlt⟩ := hT
    set x : ℝ := (#Ax : ℝ)
    set c : ℝ := (#C : ℝ)
    have hx2 : P2 p ≤ l ^ 2 * x := by
      have : P2 p ≤ l * #A₁ := by rwa [div_le_iff₀ hl0, mul_comm] at hA1
      have h2 : (#A₁ : ℝ) < l * x := by rwa [div_lt_iff₀ hl0, mul_comm] at hs
      nlinarith
    have hx : 0 < x := by
      by_contra h; rw [not_lt] at h; nlinarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg l) h]
    have hc : 0 < c := lt_of_lt_of_le (by positivity) hC
    have hxle : x ≤ P2 p := by
      have : (#Ax : ℝ) ≤ #A₁ := by exact_mod_cast card_le_card hAx
      exact le_trans this hA1le
    set s := Real.sqrt (x * c)
    have hs0 : 0 < s := Real.sqrt_pos.2 (mul_pos hx hc)
    have hs2 : s ^ 2 = x * c := Real.sq_sqrt (mul_pos hx hc).le
    have hsle : s ≤ P2 p := by
      have : s ^ 2 ≤ P2 p ^ 2 := by rw [hs2, sq]; exact mul_le_mul hxle hCle hc.le hP.le
      exact (pow_le_pow_iff_left₀ hs0.le hP.le (by norm_num)).1 this
    have hslow : P2 p / l ^ 2 ≤ s := by
      have h1 : (P2 p / l ^ 2) ^ 2 ≤ s ^ 2 := by
        rw [hs2]
        have hxl : P2 p / l ^ 2 ≤ x := by rw [div_le_iff₀ (by positivity), mul_comm]; exact hx2
        have hcl : P2 p / l ^ 2 ≤ c := by
          refine le_trans ?_ hC
          exact div_le_div_of_nonneg_left hP.le hl0 (by nlinarith)
        rw [sq]; exact mul_le_mul hxl hcl (by positivity) hx.le
      exact (pow_le_pow_iff_left₀ (by positivity) hs0.le (by norm_num)).1 h1
    have hE : s ^ 3 / l ^ 14 ≤ (Eₘ[Ax, C] : ℝ) := by
      have h1 : s ^ 3 / l ^ 14 * (P2 p * l ^ 12) ≤ (Eₘ[Ax, C] : ℝ) * (P2 p * l ^ 12) := by
        calc s ^ 3 / l ^ 14 * (P2 p * l ^ 12) = s ^ 3 * (P2 p / l ^ 2) := by
              field_simp
          _ ≤ s ^ 3 * s := mul_le_mul_of_nonneg_left hslow (by positivity)
          _ = x ^ 2 * c ^ 2 := by rw [show s ^ 3 * s = (s ^ 2) ^ 2 by ring, hs2]; ring
          _ ≤ _ := hlt.le
      exact le_of_mul_le_mul_right h1 (by positivity)
    have hAxne : Ax.Nonempty := by
      have : (0 : ℝ) < #Ax := hx
      rw [← card_pos]; exact_mod_cast this
    have hCne : C.Nonempty := by
      have : (0 : ℝ) < #C := hc
      rw [← card_pos]; exact_mod_cast this
    obtain ⟨A', hA', B', hB', h3, h4, h5⟩ := Cnmc.Explicit.BSG.bsg (K := l ^ 14) (one_le_pow₀ hl1)
      hAxne hCne hs0 hs2 hE
    have hPF' : PF l (toR A') := by
      refine plus_friendly hl A' B' ?_ ?_ ?_ ?_ (hFH.mono (hA'.trans hAx))
      · rw [div_le_iff₀ (by positivity)]
        calc P2 p ≤ l ^ 2 * x := hx2
          _ ≤ l ^ 2 * (16 * l ^ 14 * #A') := mul_le_mul_of_nonneg_left h3 (by positivity)
          _ = 16 * l ^ 16 * #A' := by ring
          _ ≤ l ^ 97 * l ^ 16 * #A' := by
              gcongr
              exact hl16.trans (le_self_pow₀ hl1 (by norm_num))
          _ = #A' * l ^ 113 := by ring
      · exact le_trans (by exact_mod_cast card_le_card (hA'.trans hAx)) hA1le
      · rw [div_le_iff₀ (by positivity)]
        have : P2 p ≤ l * c := by rwa [div_le_iff₀ hl0, mul_comm] at hC
        calc P2 p ≤ l * c := this
          _ ≤ l * (8 * l ^ 14 * #B') := mul_le_mul_of_nonneg_left h4 hl0.le
          _ = 8 * l ^ 15 * #B' := by ring
          _ ≤ l ^ 98 * l ^ 15 * #B' := by
              gcongr
              exact (by linarith : (8 : ℝ) ≤ l).trans (le_self_pow₀ hl1 (by norm_num))
          _ = #B' * l ^ 113 := by ring
      · calc (#(A' * B') : ℝ) ≤ 2 ^ 20 * (l ^ 14) ^ 8 * s := h5
          _ ≤ 2 ^ 20 * (l ^ 14) ^ 8 * P2 p := by gcongr
          _ ≤ l * (l ^ 14) ^ 8 * P2 p := by gcongr; exact le_trans (by norm_num) hl
          _ = l ^ 113 * P2 p := by ring
    have hA'pos : 0 < #A' := by
      have : (0 : ℝ) < #A' := by
        by_contra h; rw [not_lt] at h
        have : 16 * l ^ 14 * (#A' : ℝ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) h
        linarith
      exact_mod_cast this
    have hlt' : #(Ax \ A') < n := by
      have := card_le_card hA'
      rw [card_sdiff_of_subset hA', ← hn]; omega
    refine ih _ hlt' (Ap ∪ A') (Ax \ A') rfl (union_subset hAp (hA'.trans hAx))
      (sdiff_subset.trans hAx) ?_ ?_ ?_
    · exact disjoint_union_left.2 ⟨disjoint_of_subset_right sdiff_subset hdis, disjoint_sdiff⟩
    · rw [card_union_of_disjoint (disjoint_of_subset_right hA' hdis), card_sdiff_of_subset hA']
      have := card_le_card hA'; omega
    · rw [toR_union]
      exact hPF.union hl1 hPF' (disjoint_toR (disjoint_of_subset_right hA' hdis))
  exact key _ ∅ A₁ rfl (empty_subset _) subset_rfl (disjoint_empty_left _) (by simp)
    (by simpa using PF.empty l)

end PlusFriendly

end NMExt
