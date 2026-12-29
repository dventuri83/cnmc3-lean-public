/-
# Regularity of the multiplication table (Corollary C.16)

The corollary is proved for every finite group that is quasirandom enough; `SL₂(F)` is the case
used by the code.
-/
import CnmcLean.Explicit.Reduction
import CnmcLean.Explicit.Regularity
import CnmcLean.Explicit.NoRich

open Finset

namespace Cnmc

namespace Explicit

variable {Q : Type} {H : Type*} [Fintype Q] [DecidableEq Q] [Group H] [Fintype H] [DecidableEq H]

/-- The points of the table in a box `X ⊆ Γ³`, in the coordinates of the group. -/
lemma table_box {ι : H → Q} (hι : Function.Injective ι) (X : Fin 3 → Finset Q)
    (P : Q → Q → Prop) [∀ x y, Decidable (P x y)] :
    ((box X).filter (fun u => u ∈ table ι ∧ P (u 0) (u 1))).card =
      ∑ x ∈ univ.filter (fun a => ι a ∈ X 0), ∑ y ∈ univ.filter (fun b => ι b ∈ X 1),
        if x * y ∈ univ.filter (fun c => ι c ∈ X 2) then (if P (ι x) (ι y) then 1 else 0)
        else 0 := by
  rw [← Finset.sum_product']
  simp_rw [← ite_and]
  rw [← Finset.card_filter]
  symm
  refine Finset.card_bij (fun z _ => ![ι z.1, ι z.2, ι (z.1 * z.2)]) ?_ ?_ ?_
  · rintro ⟨a, b⟩ hz
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hz
    obtain ⟨⟨h0, h1⟩, h2, h3⟩ := hz
    refine Finset.mem_filter.2 ⟨Fintype.mem_piFinset.2 fun i => ?_, mem_table.2 ⟨a, b, rfl⟩, h3⟩
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  · rintro ⟨a, b⟩ _ ⟨a', b'⟩ _ h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    exact Prod.ext (hι h0) (hι h1)
  · intro u hu
    obtain ⟨hB, ht, hP⟩ := Finset.mem_filter.1 hu
    obtain ⟨a, b, rfl⟩ := mem_table.1 ht
    have hB := Fintype.mem_piFinset.1 hB
    refine ⟨(a, b), ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
    exact ⟨⟨hB 0, hB 1⟩, hB 2, hP⟩

lemma card_preim {ι : H → Q} (hι : Function.Injective ι) {X : Finset Q}
    (hX : X ⊆ univ.image ι) : (univ.filter (fun a => ι a ∈ X)).card = X.card := by
  rw [← Finset.card_image_of_injective _ hι]
  congr 1
  ext x
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨a, ha, rfl⟩; exact ha
  · intro hx
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 (hX hx)
    exact ⟨a, hx, rfl⟩

/-- `δ_RH` of Corollary C.16, with `m = 2^n`. -/
noncomputable def deltaRH (n k : ℕ) (c β ε : ℝ) : ℝ :=
  √2 * ((2 : ℝ) ^ n) ^ (β / 2 - 1 / 6) +
    (2 : ℝ) ^ (20 * k) * (((2 : ℝ) ^ n) ^ ((β - 1) / 2) + √(2 * ε) * ((2 : ℝ) ^ n) ^ (β / 2) +
      √2 * ((2 : ℝ) ^ n) ^ (β - c / 2))

/-- Step (6) of the proof of Corollary C.16: if `β ≤ c/4`, `k ≤ β n/90` and
`ε ≤ 2^{-46k-βn-5}`, then each of the four terms of `δ_RH` is at most `2^{-3k-2}`. -/
lemma deltaRH_le {n k : ℕ} {c β ε : ℝ} (hc : c ≤ 1 / 4) (hβ : 0 < β) (hβc : β ≤ c / 4)
    (hk : 1 ≤ k) (hkn : (k : ℝ) ≤ β * n / 90)
    (hε : ε ≤ (2 : ℝ) ^ (-(46 * k : ℝ) - β * n - 5)) :
    deltaRH n k c β ε ≤ (2 : ℝ) ^ (-(3 * k : ℝ)) := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hβ16 : β ≤ 1 / 16 := by linarith
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hkn' : 90 * (k : ℝ) ≤ β * n := by linarith
  have hn1 : 1440 * (k : ℝ) ≤ n := by nlinarith
  have hβn : β * n ≤ 1 / 16 * n := by gcongr
  have hcn : β * n ≤ c / 4 * n := by gcongr
  have e2 : √2 = P2 (1 / 2) := by rw [Real.sqrt_eq_rpow]
  have e20 : (2 : ℝ) ^ (20 * k) = P2 (20 * k) := by rw [← P2_nat]; push_cast; rfl
  have e : (2 : ℝ) ^ (-(3 * k : ℝ)) = 4 * P2 (-(3 * k) - 2) := by
    rw [show (4 : ℝ) = P2 2 by rw [P2]; norm_num, ← P2_add]; unfold P2; congr 1; ring
  have h3 : √(2 * ε) ≤ P2 ((-(46 * k) - β * n - 4) / 2) := by
    refine Real.sqrt_le_iff.2 ⟨(P2_pos _).le, ?_⟩
    rw [P2_pow]
    calc 2 * ε ≤ P2 1 * P2 (-(46 * k) - β * n - 5) := by
          rw [show P2 1 = 2 by simp [P2]]; exact mul_le_mul_of_nonneg_left hε (by norm_num)
      _ = _ := by rw [← P2_add]; congr 1; push_cast; ring
  rw [e, deltaRH]
  simp only [nu_rpow]
  rw [e2, e20]
  -- (i)
  have i1 : P2 (1 / 2) * P2 (n * (β / 2 - 1 / 6)) ≤ P2 (-(3 * k) - 2) := by
    rw [← P2_add]; exact P2_mono (by nlinarith)
  -- (ii)
  have i2 : P2 (20 * k) * P2 (n * ((β - 1) / 2)) ≤ P2 (-(3 * k) - 2) := by
    rw [← P2_add]; exact P2_mono (by nlinarith)
  -- (iii)
  have i3 : P2 (20 * k) * (√(2 * ε) * P2 (n * (β / 2))) ≤ P2 (-(3 * k) - 2) := by
    calc _ ≤ P2 (20 * k) * (P2 ((-(46 * k) - β * n - 4) / 2) * P2 (n * (β / 2))) := by
          have := P2_pos (20 * k : ℝ); have := P2_pos (n * (β / 2)); gcongr
      _ = _ := by rw [← P2_add, ← P2_add]; congr 1; ring
  -- (iv)
  have i4 : P2 (20 * k) * (P2 (1 / 2) * P2 (n * (β - c / 2))) ≤ P2 (-(3 * k) - 2) := by
    rw [← P2_add, ← P2_add]; exact P2_mono (by nlinarith)
  rw [mul_add, mul_add]
  linarith

set_option maxHeartbeats 1000000 in
/-- Corollary C.16, first claim, for a group `H` with `|H| ≤ m` that is `D`-quasirandom with
`D ≥ m^{1/3}/2`: the code `Π[ℒ_H ∩ K, Ext]` is regular on the boxes `X ⊆ K` of volume at least
`m^{3-β}`, with `δ = δ_RH` and `p = 2^{-19k}/|H|`. -/
theorem regular_table_delta {n k : ℕ} (hn : 1 ≤ n) (hQ : Fintype.card Q = 2 ^ n) {ι : H → Q}
    (hι : Function.Injective ι) {D : ℕ} (hquasi : IsQuasirandom H D)
    (hD : ((2 : ℝ) ^ n) ^ (1 / 3 : ℝ) / 2 ≤ D)
    {K : Fin 3 → Finset Q} (hK : ∀ i, K i ⊆ univ.image ι)
    {Ext : Q → Q → Bits (19 * k + k)} {c β ε : ℝ} (hε0 : 0 ≤ ε)
    (hE : IsNMExt Ext ((1 - c) * n) ε) :
    RegularHeavy (piCode (table ι ∩ box K) Ext) K (((2 : ℝ) ^ n) ^ (3 - β))
      ((2 : ℝ) ^ (-(19 * k : ℝ)) / Fintype.card H) (deltaRH n k c β ε) := by
  intro X hXK hbig m
  have hX : ∀ i, X i ⊆ univ.image ι := fun i => (hXK i).trans (hK i)
  rw [nu_rpow] at hbig hD
  haveI : Nontrivial Q := by
    rw [← Fintype.one_lt_card_iff_nontrivial, hQ]
    exact Nat.one_lt_two_pow (by omega)
  set h : ℝ := (Fintype.card H : ℝ) with hh
  have hh0 : 0 < h := by rw [hh]; exact_mod_cast Fintype.card_pos
  have hhν : h ≤ P2 n := by
    rw [P2_nat, hh]
    have := Fintype.card_le_of_injective ι hι
    rw [hQ] at this; exact_mod_cast this
  set A : Fin 3 → Finset H := fun i => univ.filter (fun a => ι a ∈ X i) with hA
  have hAc : ∀ i, (A i).card = (X i).card := fun i => card_preim hι (hX i)
  set x : ℝ := ((box X).card : ℝ) with hx
  have hxA : ((A 0).card : ℝ) * (A 1).card * (A 2).card = x := by
    rw [hx, Fintype.card_piFinset, Fin.prod_univ_three, hAc, hAc, hAc]; push_cast; rfl
  have hx0 : 0 < x := (P2_pos _).trans_le hbig
  -- the output alphabet
  set o : ℝ := (Fintype.card (Bits (19 * k + k)) : ℝ) with ho
  have ho' : o = P2 (20 * k) := by
    rw [ho]
    have : (Fintype.card (Bits (19 * k + k)) : ℝ) = (2 : ℝ) ^ (19 * k + k) := by simp
    rw [this, ← P2_nat]; congr 1; push_cast; ring
  have ho0 : 0 < o := ho' ▸ P2_pos _
  have ho1 : 1 ≤ o := by rw [ho']; exact Real.one_le_rpow (by norm_num) (by positivity)
  -- the two counts
  set Nm : ℝ := ((piCode (table ι ∩ box K) Ext).labCount (box X) m : ℝ) with hNm
  have hNm' : Nm = (((box X).filter
      (fun c => c ∈ table ι ∧ Ext (c 0) (c 1) = target m)).card : ℝ) := by
    rw [hNm]
    unfold Decoder.labCount
    congr 2
    refine Finset.filter_congr fun c hc => ?_
    change piDec (table ι ∩ box K) Ext c = some m ↔ _
    rw [piDec_eq, Finset.mem_inter]
    have : c ∈ box K := Fintype.piFinset_subset _ _ hXK hc
    simp only [this, and_true]
  set Lx : ℝ := (((A 0 ×ˢ A 1).filter (fun z => z.1 * z.2 ∈ A 2)).card : ℝ) with hLx
  let ψ : Bits (19 * k + k) → ℝ := fun a => (if a = target m then 1 else 0) - 1 / o
  have hψ0 : ∑ a, ψ a = 0 := by
    simp only [ψ, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← ho]; field_simp; ring
  have hψ : ∀ a, |ψ a| ≤ 1 := by
    intro a
    have h1 : 1 / o ≤ 1 := (div_le_one ho0).2 ho1
    have h2 : 0 < 1 / o := by positivity
    simp only [ψ]
    rw [abs_le]
    split_ifs <;> constructor <;> linarith
  have hS := regular_latin ι hι hε0 hE ψ hψ hψ0 (A 0) (A 1) (A 2)
  have hSeq : (∑ a ∈ A 0, ∑ b ∈ A 1, if a * b ∈ A 2 then ψ (Ext (ι a) (ι b)) else 0) =
      Nm - 1 / o * Lx := by
    have e1 : Nm = ∑ a ∈ A 0, ∑ b ∈ A 1, if a * b ∈ A 2 then
        (if Ext (ι a) (ι b) = target m then (1 : ℝ) else 0) else 0 := by
      have := table_box hι X (fun a b => Ext a b = target m)
      rw [hNm', this]; push_cast; rfl
    have e2 : Lx = ∑ a ∈ A 0, ∑ b ∈ A 1, if a * b ∈ A 2 then (1 : ℝ) else 0 := by
      rw [hLx, Finset.card_filter, ← Finset.sum_product']; push_cast; rfl
    rw [e1, e2, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    split_ifs <;> simp_all [ψ]
  rw [hSeq, hxA] at hS
  have hDpos : (0 : ℝ) < D := lt_of_lt_of_le (by have := P2_pos (n * (1 / 3)); positivity) hD
  have hMix := mixing (by exact_mod_cast hDpos) hquasi (A 0) (A 1) (A 2)
  rw [hxA] at hMix
  change |Lx - x / h| ≤ √(x * h / D) at hMix
  -- Step (2): the reference value
  have href : (2 : ℝ) ^ (-(19 * k : ℝ)) / h * x / Fintype.card (Bits k) = x / (o * h) := by
    have e : (Fintype.card (Bits k) : ℝ) = P2 k := by rw [P2_nat]; simp
    have e2 : o = P2 k * P2 (19 * k) := by rw [ho', ← P2_add]; congr 1; ring
    have e3 : (2 : ℝ) ^ (-(19 * k : ℝ)) = (P2 (19 * k))⁻¹ := Real.rpow_neg (by norm_num) _
    have := P2_pos (k : ℝ)
    have := P2_pos (19 * k : ℝ)
    rw [e, e2, e3]; field_simp
  rw [href]
  -- the four terms of `δ_RH`
  unfold deltaRH
  simp only [nu_rpow]
  have e20 : (2 : ℝ) ^ (20 * k) = o := by rw [ho', ← P2_nat]; push_cast; rfl
  rw [e20]
  have hD0 : (0 : ℝ) < D := hDpos
  have eh3 : P2 n ^ 3 = P2 (3 * n) := by rw [P2_pow]; congr 1; push_cast; ring
  have hh3 : h ^ 3 ≤ P2 (3 * n) := by rw [← eh3]; gcongr
  have hxh : 0 < x / h := by positivity
  -- `h³ ≤ m³ ≤ m^β |X|`
  have hmx : h ^ 3 ≤ P2 (n * β) * x := by
    calc h ^ 3 ≤ P2 (3 * n) := hh3
      _ = P2 (n * β) * P2 (n * (3 - β)) := by rw [← P2_add]; congr 1; ring
      _ ≤ _ := by have := P2_pos (n * β); gcongr
  -- Step (3)
  set u1 := √2 * P2 (n * (β / 2 - 1 / 6)) with hu1
  have hu10 : 0 ≤ u1 := mul_nonneg (Real.sqrt_nonneg _) (P2_pos _).le
  have s1 : x * h / D ≤ (u1 * (x / h)) ^ 2 := by
    have e1 : u1 ^ 2 = 2 * P2 (n * (β - 1 / 3)) := by
      rw [hu1, mul_pow, Real.sq_sqrt (by norm_num), P2_pow]; congr 2; push_cast; ring
    have e3 : P2 (n * β) = P2 (n * (β - 1 / 3)) * P2 (n * (1 / 3)) := by
      rw [← P2_add]; congr 1; ring
    have h1 : P2 (n * β) ≤ 2 * P2 (n * (β - 1 / 3)) * D := by
      rw [e3]
      have := mul_le_mul_of_nonneg_left hD (P2_pos (n * (β - 1 / 3))).le
      linarith
    rw [mul_pow, e1, div_pow, div_le_iff₀ hD0,
      show 2 * P2 (n * (β - 1 / 3)) * (x ^ 2 / h ^ 2) * D =
        (2 * P2 (n * (β - 1 / 3)) * D * x) * x / h ^ 2 by ring, le_div_iff₀ (by positivity)]
    calc x * h * h ^ 2 = h ^ 3 * x := by ring
      _ ≤ P2 (n * β) * x * x := by gcongr
      _ ≤ _ := by gcongr
  have hMix' : |Lx - x / h| ≤ u1 * (x / h) :=
    hMix.trans (Real.sqrt_le_iff.2 ⟨by positivity, s1⟩)
  -- Step (4)
  set u2 := P2 (n * ((β - 1) / 2)) with hu2
  have hu20 : 0 ≤ u2 := (P2_pos _).le
  have s2 : x ≤ (u2 * (x / h)) ^ 2 := by
    have e1 : u2 ^ 2 = P2 (n * (β - 1)) := by rw [hu2, P2_pow]; congr 1; push_cast; ring
    have h1 : h ^ 2 ≤ P2 (n * (β - 1)) * x := by
      calc h ^ 2 ≤ P2 n ^ 2 := by gcongr
        _ = P2 (n * (β - 1)) * P2 (n * (3 - β)) := by
          rw [P2_pow, ← P2_add]; congr 1; push_cast; ring
        _ ≤ _ := by have := P2_pos (n * (β - 1)); gcongr
    rw [mul_pow, e1, div_pow, ← mul_div_assoc, le_div_iff₀ (by positivity)]
    calc x * h ^ 2 ≤ x * (P2 (n * (β - 1)) * x) := by gcongr
      _ = _ := by ring
  set u3 := √(2 * ε) * P2 (n * (β / 2)) with hu3
  have hu30 : 0 ≤ u3 := mul_nonneg (Real.sqrt_nonneg _) (P2_pos _).le
  have s3 : 2 * ε * x * h ≤ (u3 * (x / h)) ^ 2 := by
    have e1 : u3 ^ 2 = 2 * ε * P2 (n * β) := by
      rw [hu3, mul_pow, Real.sq_sqrt (by positivity), P2_pow]; congr 2; push_cast; ring
    rw [mul_pow, e1, div_pow, ← mul_div_assoc, le_div_iff₀ (by positivity)]
    calc 2 * ε * x * h * h ^ 2 = 2 * ε * x * h ^ 3 := by ring
      _ ≤ 2 * ε * x * (P2 (n * β) * x) := by gcongr
      _ = _ := by ring
  set u4 := √2 * P2 (n * (β - c / 2)) with hu4
  have hu40 : 0 ≤ u4 := mul_nonneg (Real.sqrt_nonneg _) (P2_pos _).le
  have s4 : 2 * (2 : ℝ) ^ ((1 - c) * n) * h ^ 3 ≤ (u4 * (x / h)) ^ 2 := by
    have e1 : u4 ^ 2 = 2 * P2 (n * (2 * β - c)) := by
      rw [hu4, mul_pow, Real.sq_sqrt (by norm_num), P2_pow]; congr 2; push_cast; ring
    have h1 : P2 ((1 - c) * n) * h ^ 5 ≤ P2 (n * (2 * β - c)) * x ^ 2 := by
      calc P2 ((1 - c) * n) * h ^ 5 ≤ P2 ((1 - c) * n) * P2 n ^ 5 := by
            have := P2_pos ((1 - c) * n); gcongr
        _ = P2 (n * (2 * β - c)) * P2 (n * (3 - β)) ^ 2 := by
            rw [P2_pow, P2_pow, ← P2_add, ← P2_add]; congr 1; push_cast; ring
        _ ≤ _ := by have := P2_pos (n * (2 * β - c)); have := P2_pos (n * (3 - β)); gcongr
    rw [mul_pow, e1, div_pow, ← mul_div_assoc, le_div_iff₀ (by positivity)]
    change 2 * P2 ((1 - c) * n) * h ^ 3 * h ^ 2 ≤ _
    calc _ = 2 * (P2 ((1 - c) * n) * h ^ 5) := by ring
      _ ≤ 2 * (P2 (n * (2 * β - c)) * x ^ 2) := by gcongr
      _ = _ := by ring
  have hS' : |Nm - 1 / o * Lx| ≤ u2 * (x / h) + u3 * (x / h) + u4 * (x / h) := by
    have a2 : 0 ≤ u2 * (x / h) := by positivity
    have a3 : 0 ≤ u3 * (x / h) := by positivity
    have a4 : 0 ≤ u4 * (x / h) := by positivity
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    nlinarith [mul_nonneg a2 a3, mul_nonneg a2 a4, mul_nonneg a3 a4]
  -- Step (5): the first claim
  have h6 : |1 / o * (Lx - x / h)| ≤ 1 / o * (u1 * (x / h)) := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / o)]
    gcongr
  have h7 : Nm - x / (o * h) = (Nm - 1 / o * Lx) + 1 / o * (Lx - x / h) := by
    field_simp; ring
  rw [h7]
  refine (abs_add_le _ _).trans ((add_le_add hS' h6).trans (le_of_eq ?_))
  field_simp
  ring

/-- Corollary C.16, second claim: if moreover `β ≤ c/4`, `k ≤ β n/90` and `ε ≤ 2^{-46k-βn-5}`, then
`δ_RH ≤ 2^{-3k}`, and thus the code is regular with `δ = 2^{-3k}`. -/
theorem regular_table {n k : ℕ} (hQ : Fintype.card Q = 2 ^ n) {ι : H → Q}
    (hι : Function.Injective ι) {D : ℕ} (hquasi : IsQuasirandom H D)
    (hD : ((2 : ℝ) ^ n) ^ (1 / 3 : ℝ) / 2 ≤ D)
    {K : Fin 3 → Finset Q} (hK : ∀ i, K i ⊆ univ.image ι)
    {Ext : Q → Q → Bits (19 * k + k)} {δs β ε : ℝ} (hδs : δs ≤ 1 / 4) (hβ : 0 < β)
    (hβδ : β ≤ δs / 4) (hk : 1 ≤ k) (hkn : (k : ℝ) ≤ β * n / 90) (hε0 : 0 ≤ ε)
    (hε : ε ≤ (2 : ℝ) ^ (-(46 * k : ℝ) - β * n - 5)) (hE : IsNMExt Ext ((1 - δs) * n) ε) :
    RegularHeavy (piCode (table ι ∩ box K) Ext) K (((2 : ℝ) ^ n) ^ (3 - β))
      ((2 : ℝ) ^ (-(19 * k : ℝ)) / Fintype.card H) ((2 : ℝ) ^ (-(3 * k : ℝ))) := by
  have hn : 1 ≤ n := by
    by_contra h
    obtain rfl : n = 0 := by omega
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    simp at hkn
    linarith
  intro X hXK hbig m
  refine (regular_table_delta hn hQ hι hquasi hD hK hε0 hE X hXK hbig m).trans ?_
  have := deltaRH_le hδs hβ hβδ hk hkn hε
  gcongr

end Explicit

end Cnmc
