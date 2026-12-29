/-
# Few points in rich cells (App. C.5, Proposition C.17 and Theorem C.21)

The theorem is proved for every finite group `H` that is quasirandom and in which the square of
every nontrivial conjugacy class covers at least half of `H`; `SL2.lean` proves both properties
for `SL₂(F_q)`.
-/
import CnmcLean.Explicit.ApproxGroup
import CnmcLean.Explicit.Mixing
import CnmcLean.Explicit.LightCells
import CnmcLean.Explicit.TaoBSG

open Finset
open scoped Pointwise Combinatorics.Additive

namespace Cnmc

namespace Explicit

section Square

variable {Q H : Type*} [Fintype Q] [DecidableEq Q] [Group H] [Fintype H] [DecidableEq H]

/-- `𝓛_H = {(ι a, ι b, ι(ab)) : a, b ∈ H}`, the multiplication table of `H`. -/
def table (ι : H → Q) : Finset (Word 3 Q) :=
  univ.image (fun z : H × H => ![ι z.1, ι z.2, ι (z.1 * z.2)])

lemma mem_table {ι : H → Q} {w : Word 3 Q} :
    w ∈ table ι ↔ ∃ a b : H, w = ![ι a, ι b, ι (a * b)] := by
  simp [table, eq_comm]

/-- The graph `{(u, φ_i(u)) : u ∈ U_i}` of `φ_i` on the points `u` of `H` with `φ_i(u) ∈ H`. For
`i = 2` this is the graph `𝒢_2` of Proposition C.17. We identify `H` with its image under `ι`. -/
def gr (ι : H → Q) (φ : Fin 3 → Q → Option Q) (i : Fin 3) : Finset (H × H) :=
  univ.filter (fun z => φ i (ι z.1) = some (ι z.2))

/-- The graph `𝒢_1 = {(u, φ_1(u)) : u ∈ U_1'}` of Proposition C.17: only the points `u` with
`m^η ≤ |φ_1⁻¹(φ_1(u))| ≤ m^{1-η}`. -/
noncomputable def gr1 (ι : H → Q) (φ : Fin 3 → Q → Option Q) (η : ℝ) : Finset (H × H) :=
  (gr ι φ 0).filter (fun z => (Fintype.card Q : ℝ) ^ η ≤ ((pinv φ 0 (ι z.2)).card : ℝ) ∧
    ((pinv φ 0 (ι z.2)).card : ℝ) ≤ (Fintype.card Q : ℝ) ^ (1 - η))

variable {ι : H → Q} {φ : Fin 3 → Q → Option Q} {η : ℝ}

omit [Fintype Q] in
lemma gr_inj (hι : Function.Injective ι) (i : Fin 3) {z z' : H × H}
    (hz : z ∈ gr ι φ i) (hz' : z' ∈ gr ι φ i) (h : z.1 = z'.1) : z = z' := by
  simp only [gr, Finset.mem_filter, Finset.mem_univ, true_and] at hz hz'
  refine Prod.ext h (hι (Option.some_injective _ ?_))
  rw [← hz, ← hz', h]

omit [Fintype Q] in
lemma gr_card_le (hι : Function.Injective ι) (i : Fin 3) :
    (gr ι φ i).card ≤ Fintype.card H :=
  Finset.card_le_card_of_injOn Prod.fst (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))
    (fun _ hz _ hz' h => gr_inj hι i hz hz' h)

/-- Proposition C.17 (energy bound), squared: `Rich_η(φ)² ≤ |H| · E(𝒢_1, 𝒢_2)`. -/
lemma rich_energy (hι : Function.Injective ι) :
    Rich (table ι) φ η ^ 2 ≤ Fintype.card H * Eₘ[gr1 ι φ η, gr ι φ 1] := by
  have h1 : Rich (table ι) φ η ≤ (((gr1 ι φ η) ×ˢ (gr ι φ 1)).filter
      (fun z => z.1 * z.2 ∈ gr ι φ 2)).card := by
    unfold Rich
    rw [← Finset.card_sigma]
    set j : Q → H := Function.invFun ι
    have hj : ∀ a, j (ι a) = a := Function.leftInverse_invFun hι
    refine Finset.card_le_card_of_injOn
      (fun p => ((j (p.2 0), j (p.1 0)), (j (p.2 1), j (p.1 1)))) ?_ ?_
    · rintro ⟨w, u⟩ hp
      obtain ⟨hw, hu⟩ := Finset.mem_sigma.1 (Finset.mem_coe.1 hp)
      obtain ⟨hw, hs⟩ := Finset.mem_filter.1 hw
      obtain ⟨hu, hu'⟩ := Finset.mem_inter.1 hu
      obtain ⟨a, b, rfl⟩ := mem_table.1 hw
      obtain ⟨c, d, rfl⟩ := mem_table.1 hu
      have hu' := Fintype.mem_piFinset.1 hu'
      have u0 := (Finset.mem_filter.1 (hu' 0)).2
      have u1 := (Finset.mem_filter.1 (hu' 1)).2
      have u2 := (Finset.mem_filter.1 (hu' 2)).2
      have s0 := hs 0
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at u0 u1 u2 s0
      refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨?_, ?_⟩, ?_⟩)
      · simp only [Matrix.cons_val_zero, hj]
        exact Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, u0⟩, s0⟩
      · simp only [Matrix.cons_val_one, Matrix.cons_val_zero, hj]
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, u1⟩
      · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hj, Prod.mk_mul_mk]
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, u2⟩
    · rintro ⟨w, u⟩ hp ⟨w', u'⟩ hp' heq
      obtain ⟨hw, hu⟩ := Finset.mem_sigma.1 (Finset.mem_coe.1 hp)
      obtain ⟨hw', hu'⟩ := Finset.mem_sigma.1 (Finset.mem_coe.1 hp')
      obtain ⟨a, b, rfl⟩ := mem_table.1 (Finset.mem_filter.1 hw).1
      obtain ⟨c, d, rfl⟩ := mem_table.1 (Finset.mem_inter.1 hu).1
      obtain ⟨a', b', rfl⟩ := mem_table.1 (Finset.mem_filter.1 hw').1
      obtain ⟨c', d', rfl⟩ := mem_table.1 (Finset.mem_inter.1 hu').1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hj, Prod.mk.injEq] at heq
      obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := heq
      rfl
  calc Rich (table ι) φ η ^ 2 ≤ _ := Nat.pow_le_pow_left h1 2
    _ ≤ (gr ι φ 2).card * Eₘ[gr1 ι φ η, gr ι φ 1] := card_sq_le_card_mul_mulEnergy _ _ _
    _ ≤ _ := Nat.mul_le_mul_right _ (gr_card_le hι 2)

/-- `φ_1` takes at most `|Q|/m^η` values on `U_1'`. -/
lemma gr1_values (hι : Function.Injective ι) :
    (Fintype.card Q : ℝ) ^ η * (((gr1 ι φ η).image Prod.snd).card : ℝ) ≤ Fintype.card Q := by
  set V := (gr1 ι φ η).image Prod.snd
  have h1 : ∀ x ∈ V, (Fintype.card Q : ℝ) ^ η ≤ ((pinv φ 0 (ι x)).card : ℝ) := by
    intro x hx
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hx
    exact (Finset.mem_filter.1 hz).2.1
  have h2 : ∑ x ∈ V, (pinv φ 0 (ι x)).card ≤ Fintype.card Q := by
    rw [← Finset.card_biUnion]
    · exact Finset.card_le_univ _
    · intro x _ y _ hxy
      refine Finset.disjoint_left.2 fun u hu hu' => hxy (hι (Option.some_injective _ ?_))
      rw [← (Finset.mem_filter.1 hu).2, ← (Finset.mem_filter.1 hu').2]
  calc (Fintype.card Q : ℝ) ^ η * (V.card : ℝ) = ∑ _x ∈ V, (Fintype.card Q : ℝ) ^ η := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ ∑ x ∈ V, ((pinv φ 0 (ι x)).card : ℝ) := Finset.sum_le_sum h1
    _ ≤ _ := by exact_mod_cast h2

/-- Each fibre of `φ_1` on `U_1'` has at most `m^{1-η}` elements. -/
lemma gr1_fibre (hι : Function.Injective ι) (x : H) :
    (((gr1 ι φ η).filter (fun z => z.2 = x)).card : ℝ) ≤ (Fintype.card Q : ℝ) ^ (1 - η) := by
  by_cases hne : ((gr1 ι φ η).filter (fun z => z.2 = x)).Nonempty
  · obtain ⟨z, hz⟩ := hne
    obtain ⟨hz1, rfl⟩ := Finset.mem_filter.1 hz
    have hz' := (Finset.mem_filter.1 hz1).2
    refine le_trans ?_ hz'.2
    norm_cast
    refine Finset.card_le_card_of_injOn (fun z => ι z.1) ?_ ?_
    · rintro ⟨u, y⟩ hz'
      obtain ⟨hz1, h2⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hz')
      have := (Finset.mem_filter.1 (Finset.mem_filter.1 hz1).1).2
      simp only at h2 this
      exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [this, h2]⟩)
    · rintro ⟨u, y⟩ hz1 ⟨u', y'⟩ hz2 h
      have h1 := (Finset.mem_filter.1 (Finset.mem_coe.1 hz1)).2
      have h2 := (Finset.mem_filter.1 (Finset.mem_coe.1 hz2)).2
      exact Prod.ext (hι h) (h1.trans h2.symm)
  · rw [Finset.not_nonempty_iff_eq_empty.1 hne]
    simp only [Finset.card_empty, Nat.cast_zero]
    positivity

omit [Group H] [Fintype H] [DecidableEq H] in
/-- If `ℒ ⊆ ℒ'`, then the sum in Definition C.3 has more terms for `ℒ'`, and none of its terms
decreases. -/
lemma Rich_mono {L L' : Finset (Word 3 Q)} (h : L ⊆ L') : Rich L φ η ≤ Rich L' φ η := by
  unfold Rich
  refine (Finset.sum_le_sum fun w _ => Finset.card_le_card
    (Finset.inter_subset_inter_right h)).trans ?_
  exact Finset.sum_le_sum_of_subset (Finset.filter_subset_filter _ h)

end Square

lemma energy_trivial {G : Type*} [Group G] [DecidableEq G] (A B : Finset G) :
    Eₘ[A, B] ≤ A.card ^ 2 * B.card := by
  have : A.card ^ 2 * B.card = ((A ×ˢ A) ×ˢ B).card := by simp [sq]
  rw [this]
  unfold mulEnergy
  refine Finset.card_le_card_of_injOn (fun x => (x.1, x.2.1)) ?_ ?_
  · rintro ⟨⟨a, a'⟩, b, b'⟩ hx
    have := (Finset.mem_filter.1 (Finset.mem_coe.1 hx)).1
    simp only [Finset.mem_product] at this
    simp [this]
  · rintro ⟨⟨a, a'⟩, b, b'⟩ hx ⟨⟨c, c'⟩, d, d'⟩ hy h
    have h1 := (Finset.mem_filter.1 (Finset.mem_coe.1 hx)).2
    have h2 := (Finset.mem_filter.1 (Finset.mem_coe.1 hy)).2
    simp only [Prod.mk.injEq] at h
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
    simp only at h1 h2
    have : b' = d' := mul_left_cancel (h1.symm.trans h2)
    rw [this]

set_option maxHeartbeats 1000000 in
/-- Theorem C.21 (few points in rich cells), for every finite group `H` with the two properties
of `SL₂(F)` that the proof uses. Here `ν = m = |Σ|`, the four numbered hypotheses are the
inequalities (∗1)–(∗4) of the paper, `c = c_NR = η/(100 c_T)` and `c' = c_1 = c + 3 c_T c`. -/
theorem few_rich.{u} {Q : Type*} {H : Type u} [Fintype Q] [DecidableEq Q] [Group H] [Fintype H]
    [DecidableEq H] {ι : H → Q} (hι : Function.Injective ι)
    {C₁ : ℝ} (hC₁ : 1 ≤ C₁) (hT1 : TaoBSG.{u} C₁)
    {D : ℕ} (hD : 0 < D) (hquasi : IsQuasirandom H D)
    (hCC : ∀ d : H, d ≠ 1 → ∃ S : Finset H, (Fintype.card H : ℝ) / 2 ≤ S.card ∧
      ∀ g ∈ S, ∃ k₁ k₂ : H, (k₁ * d * k₁⁻¹) * (k₂ * d * k₂⁻¹) = g)
    {ν η c c' : ℝ} (hνQ : (Fintype.card Q : ℝ) = ν) (hν : 1 < ν)
    (hH2 : ν / 2 ≤ Fintype.card H)
    (hDν : ν ^ (1 / 3 : ℝ) / 2 ≤ D)
    (hη : 0 < η) (hc : c = η / (100 * C₁)) (hc' : c' = c + 3 * C₁ * c)
    (h1 : C₁ ≤ ν ^ (C₁ * c)) (h2 : 2 ≤ ν ^ (η - c'))
    (h3 : 2 * ν ^ (8 / 3 : ℝ) < ν ^ (3 - 3 * c')) (h4 : 4 ≤ ν ^ (0.45 * η))
    {L : Finset (Word 3 Q)} (hL : L ⊆ table ι) (φ : Fin 3 → Q → Option Q) :
    (Rich L φ η : ℝ) ≤ ν ^ (2 - c) := by
  refine (Nat.cast_le.2 (Rich_mono hL)).trans ?_
  classical
  by_contra hcon
  push Not at hcon
  have hν0 : 0 < ν := by linarith
  have hC0 : 0 < C₁ := by linarith
  have hc0 : 0 < c := by rw [hc]; positivity
  have hCc : C₁ * c = η / 100 := by rw [hc]; field_simp
  have pos : ∀ x : ℝ, 0 < ν ^ x := fun x => Real.rpow_pos_of_pos hν0 x
  have padd : ∀ x y : ℝ, ν ^ x * ν ^ y = ν ^ (x + y) := fun x y => (Real.rpow_add hν0 x y).symm
  have pone : ν = ν ^ (1 : ℝ) := (Real.rpow_one ν).symm
  have pmono : ∀ {x y : ℝ}, x ≤ y → ν ^ x ≤ ν ^ y :=
    fun h => Real.rpow_le_rpow_of_exponent_le hν.le h
  have hH : (Fintype.card H : ℝ) ≤ ν := by
    rw [← hνQ]; exact_mod_cast Fintype.card_le_of_injective ι hι
  set T := ν ^ (1 - η) with hTdef
  have hT0 : 0 < T := pos _
  set G₁ := gr1 ι φ η with hG₁def
  set G₂ := gr ι φ 1
  have hG₁sub : G₁ ⊆ gr ι φ 0 := Finset.filter_subset _ _
  have g1 : (G₁.card : ℝ) ≤ ν := le_trans (by
    exact_mod_cast (Finset.card_le_card hG₁sub).trans (gr_card_le hι 0)) hH
  have g2 : (G₂.card : ℝ) ≤ ν := le_trans (by exact_mod_cast gr_card_le hι 1) hH
  -- Step 1 (energy)
  have hE : ν ^ (3 - 2 * c) < (Eₘ[G₁, G₂] : ℝ) := by
    have e : (Rich (table ι) φ η : ℝ) ^ 2 ≤ Fintype.card H * (Eₘ[G₁, G₂] : ℝ) := by
      exact_mod_cast rich_energy hι
    have : (ν ^ (2 - c)) ^ 2 < (Rich (table ι) φ η : ℝ) ^ 2 :=
      pow_lt_pow_left₀ hcon (pos _).le (by norm_num)
    have e2 : (ν ^ (2 - c)) ^ 2 = ν * ν ^ (3 - 2 * c) := by
      nth_rewrite 2 [pone]; rw [sq, padd, padd]; congr 1; ring
    have : ν * ν ^ (3 - 2 * c) < ν * (Eₘ[G₁, G₂] : ℝ) := by
      rw [← e2]; exact this.trans_le (e.trans (by gcongr))
    exact lt_of_mul_lt_mul_left this hν0.le
  have hEpos : 0 < Eₘ[G₁, G₂] := by exact_mod_cast (pos _).trans hE
  obtain ⟨hG₁, hG₂⟩ := mulEnergy_pos_iff.1 hEpos
  -- Step 2 (hypothesis of (T1))
  set lam := ν ^ (2 * c)
  have hlam : 1 ≤ lam := Real.one_le_rpow hν.le (by linarith)
  have hhyp : (G₁.card : ℝ) ^ (3 / 2 : ℝ) * (G₂.card : ℝ) ^ (3 / 2 : ℝ) / lam ≤
      (Eₘ[G₁, G₂] : ℝ) := by
    refine le_trans ?_ hE.le
    rw [div_le_iff₀ (pos _), padd]
    calc (G₁.card : ℝ) ^ (3 / 2 : ℝ) * (G₂.card : ℝ) ^ (3 / 2 : ℝ)
        ≤ ν ^ (3 / 2 : ℝ) * ν ^ (3 / 2 : ℝ) := by gcongr
      _ = _ := by rw [padd]; congr 1; ring
  -- Step 3 (size of `Γ₁`)
  have hsize : ν ^ (1 - c) < G₁.card := by
    have e : (Eₘ[G₁, G₂] : ℝ) ≤ (G₁.card : ℝ) ^ 2 * G₂.card := by
      exact_mod_cast energy_trivial G₁ G₂
    have : ν * (ν ^ (1 - c)) ^ 2 < ν * (G₁.card : ℝ) ^ 2 := by
      calc ν * (ν ^ (1 - c)) ^ 2 = ν ^ (3 - 2 * c) := by
            nth_rewrite 1 [pone]; rw [sq, padd, padd]; congr 1; ring
        _ < _ := hE
        _ ≤ _ := e
        _ ≤ (G₁.card : ℝ) ^ 2 * ν := by gcongr
        _ = _ := by ring
    exact lt_of_pow_lt_pow_left₀ 2 (Nat.cast_nonneg _) (lt_of_mul_lt_mul_left this hν0.le)
  -- Step 4 (approximate group)
  obtain ⟨A, hA, hAcard, x, -, hxA, -⟩ := hT1 (H × H) lam hlam G₁ G₂ hG₁ hG₂ hhyp
  set l₁ := C₁ * lam ^ C₁
  have hl₁ : l₁ ≤ ν ^ (3 * C₁ * c) := by
    have : lam ^ C₁ = ν ^ (2 * C₁ * c) := by
      simp only [lam]; rw [← Real.rpow_mul hν0.le]; congr 1; ring
    calc l₁ = C₁ * ν ^ (2 * C₁ * c) := by simp only [l₁, this]
      _ ≤ ν ^ (C₁ * c) * ν ^ (2 * C₁ * c) := by gcongr
      _ = _ := by rw [padd]; congr 1; ring
  have hl₁0 : 0 < l₁ := by
    have : 0 < lam ^ C₁ := Real.rpow_pos_of_pos (by linarith) _
    positivity
  have hAν : (A.card : ℝ) ≤ l₁ * ν := by
    refine hAcard.trans ?_
    rw [mul_assoc]
    gcongr
    calc (G₁.card : ℝ) ^ (1 / 2 : ℝ) * (G₂.card : ℝ) ^ (1 / 2 : ℝ)
        ≤ ν ^ (1 / 2 : ℝ) * ν ^ (1 / 2 : ℝ) := by gcongr
      _ = ν := by rw [padd]; norm_num
  set Z := G₁ ∩ ({x} * A)
  have hZ : ν ^ (1 - c') < Z.card := by
    refine lt_of_lt_of_le ?_ hxA
    rw [lt_div_iff₀ hl₁0]
    calc ν ^ (1 - c') * l₁ ≤ ν ^ (1 - c') * ν ^ (3 * C₁ * c) := by gcongr
      _ = ν ^ (1 - c) := by rw [padd]; congr 1; rw [hc']; ring
      _ < _ := hsize
  have hZ0 : (0 : ℝ) < Z.card := (pos _).trans hZ
  have hZmem : ∀ z ∈ Z, x⁻¹ * z ∈ A := by
    intro z hz
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_mul.1 (Finset.mem_inter.1 hz).2
    rw [Finset.mem_singleton.1 ha, inv_mul_cancel_left]; exact hb
  -- Step 5 (the projection `P₁`)
  set P₁ := A.image Prod.fst
  have hP₁ : ν ^ (1 - c') < P₁.card := by
    refine hZ.trans_le ?_
    norm_cast
    refine Finset.card_le_card_of_injOn (fun z => x.1⁻¹ * z.1) ?_ ?_
    · intro z hz
      exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨_, hZmem z hz, rfl⟩)
    · intro z hz z' hz' h
      exact gr_inj hι 0 (hG₁sub (Finset.mem_inter.1 hz).1) (hG₁sub (Finset.mem_inter.1 hz').1)
        (mul_left_cancel h)
  have hP₁inv : ∀ a ∈ P₁, a⁻¹ ∈ P₁ := by
    intro a ha
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 ha
    exact Finset.mem_image.2 ⟨z⁻¹, hA.inv_mem hz, rfl⟩
  -- Step 6 (lower bound on `Q₂`)
  obtain ⟨z₀, hz₀, hmz⟩ : ∃ z₀ ∈ G₁.image Prod.snd,
      (Z.card : ℝ) * ν ^ η / ν ≤ ((Z.filter (fun z => z.2 = z₀)).card : ℝ) := by
    by_contra hno
    push Not at hno
    have hv := gr1_values (φ := φ) (η := η) hι
    rw [hνQ] at hv
    have hsum : (Z.card : ℝ) =
        ∑ y ∈ G₁.image Prod.snd, ((Z.filter (fun z => z.2 = y)).card : ℝ) := by
      exact_mod_cast Finset.card_eq_sum_card_fiberwise (f := Prod.snd)
        (fun z hz => Finset.mem_image_of_mem _ (Finset.mem_inter.1 hz).1)
    have hlt : (Z.card : ℝ) < ∑ _y ∈ G₁.image Prod.snd, (Z.card : ℝ) * ν ^ η / ν := by
      nth_rewrite 1 [hsum]
      exact Finset.sum_lt_sum_of_nonempty (hG₁.image _) hno
    rw [Finset.sum_const, nsmul_eq_mul] at hlt
    have : ((G₁.image Prod.snd).card : ℝ) * ((Z.card : ℝ) * ν ^ η / ν) =
        Z.card * ((ν ^ η * ((G₁.image Prod.snd).card : ℝ)) / ν) := by ring
    rw [this] at hlt
    have : (ν ^ η * ((G₁.image Prod.snd).card : ℝ)) / ν ≤ 1 := by
      rw [div_le_one hν0]; exact hv
    nlinarith
  have hD2 : 1 < (IsApproxGroup.ker A 2).card := by
    have low : (2 : ℝ) < ((Z.filter (fun z => z.2 = z₀)).card : ℝ) := by
      refine lt_of_lt_of_le ?_ hmz
      rw [lt_div_iff₀ hν0]
      calc 2 * ν ≤ ν ^ (η - c') * ν := by gcongr
        _ = ν ^ (1 - c') * ν ^ η := by
            nth_rewrite 2 [pone]; rw [padd, padd]; congr 1; ring
        _ < Z.card * ν ^ η := by have := pos η; gcongr
    have hne : (Z.filter (fun z => z.2 = z₀)).Nonempty := by
      have h0 : (0 : ℝ) < ((Z.filter (fun z => z.2 = z₀)).card : ℝ) := by linarith
      exact Finset.card_pos.1 (by exact_mod_cast h0)
    obtain ⟨u, hu⟩ := hne
    obtain ⟨huZ, hu2⟩ := Finset.mem_filter.1 hu
    have : (Z.filter (fun z => z.2 = z₀)).card ≤ (IsApproxGroup.ker A 2).card := by
      refine Finset.card_le_card_of_injOn (fun z => u.1⁻¹ * z.1) ?_ ?_
      · intro z hz
        obtain ⟨hzZ, hz2⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hz)
        rw [Finset.mem_coe, IsApproxGroup.mem_ker, sq]
        refine Finset.mem_mul.2 ⟨_, hA.inv_mem (hZmem u huZ), _, hZmem z hzZ, ?_⟩
        refine Prod.ext ?_ ?_
        · simp [mul_assoc]
        · simp [hu2, hz2]
      · intro z hz z' hz' h
        exact gr_inj hι 0 (hG₁sub (Finset.mem_inter.1 (Finset.mem_filter.1 hz).1).1)
          (hG₁sub (Finset.mem_inter.1 (Finset.mem_filter.1 hz').1).1) (mul_left_cancel h)
    have l2 : (2 : ℝ) < (IsApproxGroup.ker A 2).card := low.trans_le (by exact_mod_cast this)
    have : 2 < (IsApproxGroup.ker A 2).card := by exact_mod_cast l2
    omega
  -- Step 7 (upper bound on `Q₁₆`)
  set P₂ := A.image Prod.snd
  have hZP : (Z.card : ℝ) ≤ P₂.card * T := by
    have hsum : (Z.card : ℝ) =
        ∑ y ∈ Z.image Prod.snd, ((Z.filter (fun z => z.2 = y)).card : ℝ) := by
      exact_mod_cast Finset.card_eq_sum_card_fiberwise (f := Prod.snd)
        (fun z hz => Finset.mem_image_of_mem _ hz)
    have hfib : ∀ y ∈ Z.image Prod.snd, ((Z.filter (fun z => z.2 = y)).card : ℝ) ≤ T := by
      intro y _
      have hf := gr1_fibre (φ := φ) (η := η) hι y
      rw [hνQ] at hf
      refine le_trans ?_ hf
      exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ Finset.inter_subset_left)
    have hcard : (Z.image Prod.snd).card ≤ P₂.card := by
      refine Finset.card_le_card_of_injOn (fun y => x.2⁻¹ * y) ?_ (fun _ _ _ _ h =>
        mul_left_cancel h)
      intro y hy
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
      exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨_, hZmem z hz, rfl⟩)
    rw [hsum]
    refine (Finset.sum_le_sum hfib).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    gcongr
  have hD16 : ((IsApproxGroup.ker A 16).card : ℝ) * Z.card ≤ l₁ ^ 17 * ν * T := by
    calc ((IsApproxGroup.ker A 16).card : ℝ) * Z.card
        ≤ (IsApproxGroup.ker A 16).card * (P₂.card * T) := by gcongr
      _ = ((IsApproxGroup.ker A 16).card * P₂.card) * T := by ring
      _ ≤ (l₁ ^ 16 * A.card) * T := mul_le_mul_of_nonneg_right (hA.ker_card 16) hT0.le
      _ ≤ (l₁ ^ 16 * (l₁ * ν)) * T := by gcongr
      _ = _ := by ring
  -- Step 8 (`P₁³ = H`)
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  have hHr : (0 : ℝ) < Fintype.card H := by exact_mod_cast Fintype.card_pos
  have hP3 : ∀ g : H, ∃ a ∈ P₁, ∃ b ∈ P₁, ∃ p ∈ P₁, g = a * b * p := by
    intro g
    have mix := (abs_le.1 (mixing hD hquasi P₁ P₁ ({g} * P₁))).1
    have hcg : ({g} * P₁).card = P₁.card := by
      rw [Finset.singleton_mul, Finset.card_smul_finset]
    rw [hcg] at mix
    have hPc : (0 : ℝ) < P₁.card := (pos _).trans hP₁
    set P : ℝ := (P₁.card : ℝ)
    have cube : (Fintype.card H : ℝ) ^ 3 / D < P ^ 3 := by
      calc (Fintype.card H : ℝ) ^ 3 / D ≤ ν ^ 3 / (ν ^ (1 / 3 : ℝ) / 2) := by
            have := pos (1 / 3 : ℝ)
            gcongr
        _ = 2 * ν ^ (8 / 3 : ℝ) := by
            have e : ν ^ 3 = ν ^ (8 / 3 : ℝ) * ν ^ (1 / 3 : ℝ) := by
              rw [padd, ← Real.rpow_natCast]; norm_num
            rw [e]; have := pos (1 / 3 : ℝ); field_simp
        _ < ν ^ (3 - 3 * c') := h3
        _ = (ν ^ (1 - c')) ^ 3 := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hν0.le]; congr 1; push_cast; ring
        _ < P ^ 3 := pow_lt_pow_left₀ hP₁ (pos _).le (by norm_num)
    have hsq : √(P * P * P * Fintype.card H / D) < P * P * P / Fintype.card H := by
      rw [Real.sqrt_lt' (by positivity)]
      have : P * P * P * Fintype.card H / D =
          (P ^ 3 / (Fintype.card H : ℝ) ^ 2) * ((Fintype.card H : ℝ) ^ 3 / D) := by
        field_simp
      rw [this]
      calc _ < (P ^ 3 / (Fintype.card H : ℝ) ^ 2) * P ^ 3 := by gcongr
        _ = _ := by ring
    have hpos : (0 : ℝ) < (((P₁ ×ˢ P₁).filter (fun z => z.1 * z.2 ∈ {g} * P₁)).card : ℝ) := by
      linarith
    obtain ⟨⟨a, b⟩, hab⟩ := Finset.card_pos.1 (by exact_mod_cast hpos)
    obtain ⟨hab, hmem⟩ := Finset.mem_filter.1 hab
    obtain ⟨ha, hb⟩ := Finset.mem_product.1 hab
    obtain ⟨g', hg', p, hp, hgp⟩ := Finset.mem_mul.1 hmem
    rw [Finset.mem_singleton.1 hg'] at hgp
    exact ⟨a, ha, b, hb, p⁻¹, hP₁inv p hp, by simp only at hgp; rw [← hgp]; group⟩
  -- Step 9 (a whole class in `Q₈`)
  obtain ⟨d, hd, hd1⟩ : ∃ d ∈ IsApproxGroup.ker A 2, d ≠ 1 := by
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 hD2
    by_cases h : a = 1
    · exact ⟨b, hb, fun h' => hab (h.trans h'.symm)⟩
    · exact ⟨a, ha, h⟩
  have hclass : ∀ g : H, g * d * g⁻¹ ∈ IsApproxGroup.ker A 8 := by
    intro g
    obtain ⟨a, ha, b, hb, p, hp, rfl⟩ := hP3 g
    have := hA.ker_conj ha (hA.ker_conj hb (hA.ker_conj hp hd))
    have e : a * b * p * d * (a * b * p)⁻¹ = a * (b * (p * d * p⁻¹) * b⁻¹) * a⁻¹ := by group
    rw [e]; exact this
  -- Step 10 (contradiction)
  obtain ⟨S, hS, hSd⟩ := hCC d hd1
  have hS16 : S ⊆ IsApproxGroup.ker A 16 := by
    intro g hg
    obtain ⟨k₁, k₂, rfl⟩ := hSd g hg
    exact IsApproxGroup.ker_mul (i := 8) (j := 8) (hclass k₁) (hclass k₂)
  have hlow : ν / 4 ≤ (IsApproxGroup.ker A 16).card := by
    have : (S.card : ℝ) ≤ (IsApproxGroup.ker A 16).card := by
      exact_mod_cast Finset.card_le_card hS16
    linarith
  have hl17 : l₁ ^ 17 ≤ ν ^ (51 * C₁ * c) := by
    calc l₁ ^ 17 ≤ (ν ^ (3 * C₁ * c)) ^ 17 := by gcongr
      _ = _ := by rw [← Real.rpow_natCast, ← Real.rpow_mul hν0.le]; congr 1; push_cast; ring
  have hup : ((IsApproxGroup.ker A 16).card : ℝ) < ν ^ (1 - 0.45 * η) := by
    have e1 : l₁ ^ 17 * ν * T ≤ ν ^ (51 * C₁ * c + 1 + (1 - η)) := by
      calc l₁ ^ 17 * ν * T ≤ ν ^ (51 * C₁ * c) * ν * ν ^ (1 - η) := by rw [hTdef]; gcongr
        _ = ν ^ (51 * C₁ * c) * ν ^ (1 : ℝ) * ν ^ (1 - η) := by rw [Real.rpow_one]
        _ = _ := by rw [padd, padd]
    have hexp : 51 * C₁ * c + 1 + (1 - η) ≤ (1 - 0.45 * η) + (1 - c') := by
      have : c ≤ η / 100 := by rw [← hCc]; nlinarith
      have e1 : 51 * C₁ * c = 51 * (C₁ * c) := by ring
      have e2 : 3 * C₁ * c = 3 * (C₁ * c) := by ring
      rw [hc', e1, e2, hCc]; linarith
    have e2 : ((IsApproxGroup.ker A 16).card : ℝ) * Z.card ≤
        ν ^ (1 - 0.45 * η) * ν ^ (1 - c') := by
      rw [padd]; exact hD16.trans (e1.trans (pmono hexp))
    have e3 : ν ^ (1 - 0.45 * η) * ν ^ (1 - c') < ν ^ (1 - 0.45 * η) * Z.card := by
      have := pos (1 - 0.45 * η); gcongr
    exact lt_of_mul_lt_mul_right (e2.trans_lt e3) hZ0.le
  have e : ν ^ (0.45 * η) * ν ^ (1 - 0.45 * η) = ν := by
    nth_rewrite 3 [pone]; rw [padd]; congr 1; ring
  have := mul_le_mul_of_nonneg_right h4 (pos (1 - 0.45 * η)).le
  rw [e] at this
  linarith

/-- Theorem C.21 without the hypothesis (T1): this is `few_rich` with `c_T = cTao`, since `taoBSG`
proves (T1) for this constant. -/
theorem few_rich_cTao {Q H : Type*} [Fintype Q] [DecidableEq Q] [Group H] [Fintype H]
    [DecidableEq H] {ι : H → Q} (hι : Function.Injective ι)
    {D : ℕ} (hD : 0 < D) (hquasi : IsQuasirandom H D)
    (hCC : ∀ d : H, d ≠ 1 → ∃ S : Finset H, (Fintype.card H : ℝ) / 2 ≤ S.card ∧
      ∀ g ∈ S, ∃ k₁ k₂ : H, (k₁ * d * k₁⁻¹) * (k₂ * d * k₂⁻¹) = g)
    {ν η c c' : ℝ} (hνQ : (Fintype.card Q : ℝ) = ν) (hν : 1 < ν)
    (hH2 : ν / 2 ≤ Fintype.card H)
    (hDν : ν ^ (1 / 3 : ℝ) / 2 ≤ D)
    (hη : 0 < η) (hc : c = η / (100 * cTao)) (hc' : c' = c + 3 * cTao * c)
    (h1 : cTao ≤ ν ^ (cTao * c)) (h2 : 2 ≤ ν ^ (η - c'))
    (h3 : 2 * ν ^ (8 / 3 : ℝ) < ν ^ (3 - 3 * c')) (h4 : 4 ≤ ν ^ (0.45 * η))
    {L : Finset (Word 3 Q)} (hL : L ⊆ table ι) (φ : Fin 3 → Q → Option Q) :
    (Rich L φ η : ℝ) ≤ ν ^ (2 - c) :=
  few_rich hι one_le_cTao taoBSG hD hquasi hCC hνQ hν hH2 hDν hη hc hc' h1 h2 h3 h4 hL φ

end Explicit

end Cnmc
