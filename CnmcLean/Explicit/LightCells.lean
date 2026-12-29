/-
# The light cells of the code `Π[ℒ, Ext]` (Appendix C.2)

Lemma C.2 (`latin_box`), the rich cells (`Rich`), the three classes of points in light cells, and
the three propositions that bound them: `card_ZC` (non-malleable class), `card_ZU` (very different
sides) and `card_ZR` (the other points lie in rich cells).
-/
import CnmcLean.Explicit.Extractor
import CnmcLean.Skeleton.Criterion

open Finset

namespace Cnmc

namespace Explicit

variable {Q O : Type*} [Fintype Q] [DecidableEq Q] [Fintype O] [DecidableEq O]

/-- A partial Latin square: any two coordinates of a point determine the point. -/
def IsLatin (L : Finset (Word 3 Q)) : Prop :=
  ∀ u ∈ L, ∀ v ∈ L, ∀ i j, i ≠ j → u i = v i → u j = v j → u = v

omit [Fintype Q] [DecidableEq Q] in
lemma IsLatin.subset {L V : Finset (Word 3 Q)} (hL : IsLatin L) (h : V ⊆ L) : IsLatin V :=
  fun u hu v hv => hL u (h hu) v (h hv)

omit [Fintype Q] [DecidableEq Q] in
/-- Condition (D) of the criterion for a partial Latin square. -/
lemma IsLatin.injOn {L : Finset (Word 3 Q)} (hL : IsLatin L) (T : Finset (Fin 3))
    (hT : T.card = 3 - 1) :
    Set.InjOn (fun q : Word 3 Q => fun i : T => q i) (L : Set (Word 3 Q)) := by
  intro u hu v hv h
  obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.1 (by omega : 1 < T.card)
  exact hL u hu v hv i j hij (congrFun h ⟨i, hi⟩) (congrFun h ⟨j, hj⟩)

omit [Fintype Q] in
/-- Lemma C.2 (light boxes), cubed: `|ℒ ∩ X|³ ≤ |X|²`. -/
lemma latin_box {L : Finset (Word 3 Q)} (hL : IsLatin L) (X : Fin 3 → Finset Q) :
    (L ∩ box X).card ^ 3 ≤ (box X).card ^ 2 := by
  have h : ∀ i j, i ≠ j → (L ∩ box X).card ≤ (X i).card * (X j).card := by
    intro i j hij
    rw [← Finset.card_product]
    refine Finset.card_le_card_of_injOn (fun u => (u i, u j)) ?_ ?_
    · intro u hu
      have := Fintype.mem_piFinset.1 (Finset.mem_inter.1 (Finset.mem_coe.1 hu)).2
      exact Finset.mem_coe.2 (Finset.mem_product.2 ⟨this i, this j⟩)
    · intro u hu v hv huv
      simp only [Prod.mk.injEq] at huv
      exact hL u (Finset.mem_inter.1 hu).1 v (Finset.mem_inter.1 hv).1 i j hij huv.1 huv.2
  have h01 := h 0 1 (by decide)
  have h12 := h 1 2 (by decide)
  have h02 := h 0 2 (by decide)
  have e : (box X).card = (X 0).card * (X 1).card * (X 2).card := by
    rw [Fintype.card_piFinset, Fin.prod_univ_three]
  calc (L ∩ box X).card ^ 3 = (L ∩ box X).card * (L ∩ box X).card * (L ∩ box X).card := by ring
    _ ≤ ((X 0).card * (X 1).card) * ((X 1).card * (X 2).card) * ((X 0).card * (X 2).card) := by
        gcongr
    _ = _ := by rw [e]; ring

/-! ### Rich cells -/

/-- `φ_i⁻¹(x)`, for a partial function `φ_i` from `Σ` to `Σ`. A partial function is a function
`Σ → Option Σ`, and its domain is the set of the points where the value is not `none`. -/
def pinv (φ : Fin 3 → Q → Option Q) (i : Fin 3) (x : Q) : Finset Q :=
  univ.filter (fun u => φ i u = some x)

/-- Definition C.3 (rich cells): `Rich_η(φ) = ∑_w |ℒ ∩ φ⁻¹(w)|`, where `w` ranges over the points of `ℒ` with
`m^η ≤ |φ_i⁻¹(w_i)| ≤ m^{1-η}` for every `i`, and `m = |Σ|`. -/
noncomputable def Rich (L : Finset (Word 3 Q)) (φ : Fin 3 → Q → Option Q) (η : ℝ) : ℕ :=
  ∑ w ∈ L.filter (fun w => ∀ i, (Fintype.card Q : ℝ) ^ η ≤ ((pinv φ i (w i)).card : ℝ) ∧
      ((pinv φ i (w i)).card : ℝ) ≤ (Fintype.card Q : ℝ) ^ (1 - η)),
    (L ∩ box (fun i => pinv φ i (w i))).card

/-! ### The three classes (Definition C.4)

`V` is the set `Γ` of the codewords, `B` a box and `f` a tampering function. -/

section Classes

variable (V : Finset (Word 3 Q)) (B : Fin 3 → Finset Q) (f : Tamper 3 Q)

/-- `b_i = |B_i^{γ̃_i}|`, where `γ̃ = f(γ)`. -/
def sd (i : Fin 3) (γ : Word 3 Q) : ℕ := (preSide B f i (f i (γ i))).card

/-- `Z`: the codewords of `B` that `f` maps to another codeword whose cell box is light. -/
noncomputable def Zset (vh : ℝ) : Finset (Word 3 Q) :=
  (V ∩ box B).filter (fun γ => f.apply γ ∈ V ∧ f.apply γ ≠ γ ∧
    ((cbTo B f (f.apply γ)).card : ℝ) < vh)

/-- The class `Z_C`: `b_1 ≤ κ` and `b_2 ≤ κ`. -/
noncomputable def ZC (vh κ : ℝ) : Finset (Word 3 Q) :=
  (Zset V B f vh).filter (fun γ => (sd B f 0 γ : ℝ) ≤ κ ∧ (sd B f 1 γ : ℝ) ≤ κ)

/-- The class `Z_U`: the points of `Z ∖ Z_C` with `max_i b_i ≥ R min_i b_i`, for `R = m^η`. -/
noncomputable def ZU (vh κ R : ℝ) : Finset (Word 3 Q) :=
  (Zset V B f vh \ ZC V B f vh κ).filter (fun γ => ∃ i j, R * sd B f j γ ≤ sd B f i γ)

/-- The class `Z_R = Z ∖ (Z_C ∪ Z_U)`. -/
noncomputable def ZR (vh κ R : ℝ) : Finset (Word 3 Q) :=
  Zset V B f vh \ (ZC V B f vh κ ∪ ZU V B f vh κ R)

variable {V B f}

lemma card_Zset (vh κ R : ℝ) : (Zset V B f vh).card ≤
    (ZC V B f vh κ).card + (ZU V B f vh κ R).card + (ZR V B f vh κ R).card := by
  have : Zset V B f vh ⊆ ZC V B f vh κ ∪ ZU V B f vh κ R ∪ ZR V B f vh κ R := by
    intro γ h
    by_cases h' : γ ∈ ZC V B f vh κ ∪ ZU V B f vh κ R
    · exact Finset.mem_union_left _ h'
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨h, h'⟩)
  exact (Finset.card_le_card this).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_right (Finset.card_union_le _ _) _))

omit [Fintype Q] in
lemma mem_preSide_self {γ : Word 3 Q} (h : γ ∈ box B) (i : Fin 3) :
    γ i ∈ preSide B f i (f i (γ i)) :=
  Finset.mem_filter.2 ⟨Fintype.mem_piFinset.1 h i, rfl⟩

/-- `∑_x |B_i^x| ≤ m`. -/
lemma sum_preSide (i : Fin 3) : ∑ x, (preSide B f i x).card ≤ Fintype.card Q := by
  rw [← Finset.card_biUnion (fun x _ y _ h => (cellSides B f i).1 x y h)]
  exact Finset.card_le_univ _

/-- One pair `(i, j)` in the proof of Proposition C.6: at most `m²/R` points `γ` have
`b_i ≥ R b_j`. -/
lemma card_pair (hV : IsLatin V) {R : ℝ} (hR : 0 < R) {i j l : Fin 3} (hij : i ≠ j)
    (hil : i ≠ l) (hjl : j ≠ l) :
    (((V ∩ box B).filter (fun γ => f.apply γ ∈ V ∧ R * sd B f j γ ≤ sd B f i γ)).card : ℝ) ≤
        (Fintype.card Q : ℝ) ^ 2 / R := by
  set Z := (V ∩ box B).filter (fun γ => f.apply γ ∈ V ∧ R * sd B f j γ ≤ sd B f i γ)
  set W := Z.image (fun u => f.apply u)
  have hWV : ∀ w ∈ W, w ∈ V ∧
      R * ((preSide B f j (w j)).card : ℝ) ≤ ((preSide B f i (w i)).card : ℝ) := by
    intro w hw
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hw
    exact (Finset.mem_filter.1 hu).2
  -- the points with a fixed image
  have hfib : ∀ w ∈ W, ((Z.filter (fun u => f.apply u = w)).card : ℝ) ≤
      (preSide B f j (w j)).card * (preSide B f l (w l)).card := by
    intro w _
    rw [← Nat.cast_mul, ← Finset.card_product]
    norm_cast
    refine Finset.card_le_card_of_injOn (fun u => (u j, u l)) ?_ ?_
    · intro u hu
      obtain ⟨huZ, rfl⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hu)
      have hB := (Finset.mem_inter.1 (Finset.mem_filter.1 huZ).1).2
      exact Finset.mem_coe.2 (Finset.mem_product.2 ⟨mem_preSide_self hB j, mem_preSide_self hB l⟩)
    · intro u hu v hv huv
      have hu := (Finset.mem_inter.1 (Finset.mem_filter.1
        (Finset.mem_filter.1 (Finset.mem_coe.1 hu)).1).1).1
      have hv := (Finset.mem_inter.1 (Finset.mem_filter.1
        (Finset.mem_filter.1 (Finset.mem_coe.1 hv)).1).1).1
      simp only [Prod.mk.injEq] at huv
      exact hV u hu v hv j l hjl huv.1 huv.2
  have hZ : (Z.card : ℝ) = ∑ w ∈ W, ((Z.filter (fun u => f.apply u = w)).card : ℝ) := by
    exact_mod_cast Finset.card_eq_sum_card_image (fun u => f.apply u) Z
  rw [le_div_iff₀ hR, hZ, Finset.sum_mul]
  calc ∑ w ∈ W, ((Z.filter (fun u => f.apply u = w)).card : ℝ) * R
      ≤ ∑ w ∈ W, ((preSide B f i (w i)).card : ℝ) * (preSide B f l (w l)).card := by
        refine Finset.sum_le_sum fun w hw => ?_
        calc _ ≤ ((preSide B f j (w j)).card * (preSide B f l (w l)).card : ℝ) * R := by
              gcongr; exact hfib w hw
          _ = (R * (preSide B f j (w j)).card) * (preSide B f l (w l)).card := by ring
          _ ≤ _ := by gcongr; exact (hWV w hw).2
    _ = ∑ z ∈ W.image (fun w => (w i, w l)),
          ((preSide B f i z.1).card : ℝ) * (preSide B f l z.2).card := by
        rw [Finset.sum_image (s := W) (g := fun w => (w i, w l))]
        intro w hw w' hw' h
        simp only [Prod.mk.injEq] at h
        exact hV w (hWV w hw).1 w' (hWV w' hw').1 i l hil h.1 h.2
    _ ≤ ∑ z : Q × Q, ((preSide B f i z.1).card : ℝ) * (preSide B f l z.2).card :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => by positivity
    _ = (∑ x, ((preSide B f i x).card : ℝ)) * ∑ x, ((preSide B f l x).card : ℝ) := by
        rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
    _ ≤ (Fintype.card Q : ℝ) * Fintype.card Q := by
        gcongr
        · exact_mod_cast sum_preSide (B := B) (f := f) i
        · exact_mod_cast sum_preSide (B := B) (f := f) l
    _ = _ := by ring

/-- Proposition C.6 (very different sides): `|Z_U| ≤ 6 m²/R` for every `R > 1`;
the paper has `R = m^η`. -/
theorem card_ZU (hV : IsLatin V) {vh κ R : ℝ} (hR : 1 < R) :
    ((ZU V B f vh κ R).card : ℝ) ≤ 6 * ((Fintype.card Q : ℝ) ^ 2 / R) := by
  classical
  let P : Fin 3 → Fin 3 → Finset (Word 3 Q) := fun i j =>
    (V ∩ box B).filter (fun γ => f.apply γ ∈ V ∧ R * sd B f j γ ≤ sd B f i γ)
  let I : Finset (Fin 3 × Fin 3) := univ.filter (fun p => p.1 ≠ p.2)
  have hcov : ZU V B f vh κ R ⊆ I.biUnion (fun p => P p.1 p.2) := by
    intro γ hγ
    obtain ⟨h1, i, j, hij⟩ := Finset.mem_filter.1 hγ
    obtain ⟨h1, h2, -⟩ := Finset.mem_filter.1 (Finset.mem_sdiff.1 h1).1
    refine Finset.mem_biUnion.2 ⟨(i, j), Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩,
      Finset.mem_filter.2 ⟨h1, h2, hij⟩⟩
    rintro (h : i = j)
    subst h
    have : (0 : ℝ) < sd B f i γ := by
      exact_mod_cast Finset.card_pos.2 ⟨_, mem_preSide_self (Finset.mem_inter.1 h1).2 i⟩
    nlinarith
  have hthird : ∀ a b : Fin 3, a ≠ b → ∃ c, a ≠ c ∧ b ≠ c := by decide
  calc ((ZU V B f vh κ R).card : ℝ) ≤ ((I.biUnion (fun p => P p.1 p.2)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hcov
    _ ≤ ∑ p ∈ I, ((P p.1 p.2).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _p ∈ I, (Fintype.card Q : ℝ) ^ 2 / R := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hne : p.1 ≠ p.2 := (Finset.mem_filter.1 hp).2
        obtain ⟨c, hc1, hc2⟩ := hthird _ _ hne
        exact card_pair hV (by linarith) hne hc1 hc2
    _ = _ := by
        rw [Finset.sum_const, nsmul_eq_mul]
        have : I.card = 6 := by decide
        rw [this]; norm_num

/-- The restriction of `f_i` to `B_i`, as a partial function. -/
def restr (B : Fin 3 → Finset Q) (f : Tamper 3 Q) (i : Fin 3) (u : Q) : Option Q :=
  if u ∈ B i then some (f i u) else none

lemma pinv_restr (i : Fin 3) (x : Q) : pinv (restr B f) i x = preSide B f i x := by
  ext u
  rw [pinv, Finset.mem_filter, preSide, Finset.mem_filter]
  unfold restr
  by_cases h : u ∈ B i <;> simp [h]

/-- Proposition C.7 (the other points lie in rich cells): `|Z_R| ≤ Rich_η(φ)`, where `φ_i` is the restriction of `f_i`
to `B_i`, `κ = m^{6η}`, `v_h = m^{3-6η}` and `R = m^η`. -/
theorem card_ZR {L : Finset (Word 3 Q)} (hVL : V ⊆ L) {η : ℝ} (hη : 0 ≤ η)
    (hQ : 1 ≤ Fintype.card Q) :
    (ZR V B f ((Fintype.card Q : ℝ) ^ (3 - 6 * η)) ((Fintype.card Q : ℝ) ^ (6 * η))
      ((Fintype.card Q : ℝ) ^ η)).card ≤ Rich L (restr B f) η := by
  set m : ℝ := (Fintype.card Q : ℝ) with hm
  have hm1 : 1 ≤ m := by rw [hm]; exact_mod_cast hQ
  have hm0 : 0 < m := by linarith
  have pos : ∀ x : ℝ, 0 < m ^ x := fun x => Real.rpow_pos_of_pos hm0 x
  have padd : ∀ x y : ℝ, m ^ x * m ^ y = m ^ (x + y) := fun x y => (Real.rpow_add hm0 x y).symm
  have pmono : ∀ {x y : ℝ}, x ≤ y → m ^ x ≤ m ^ y :=
    fun h => Real.rpow_le_rpow_of_exponent_le hm1 h
  unfold Rich
  rw [← Finset.card_sigma]
  refine Finset.card_le_card_of_injOn (fun u => ⟨f.apply u, u⟩) ?_ ?_
  · intro γ hγ
    obtain ⟨hZ, hn⟩ := Finset.mem_sdiff.1 (Finset.mem_coe.1 hγ)
    have hnC : γ ∉ ZC V B f (m ^ (3 - 6 * η)) (m ^ (6 * η)) := fun h =>
      hn (Finset.mem_union_left _ h)
    have hnU : ¬ ∃ i j, m ^ η * sd B f j γ ≤ sd B f i γ := fun h =>
      hn (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_sdiff.2 ⟨hZ, hnC⟩, h⟩))
    push Not at hnU
    obtain ⟨h1, h2, -, h4⟩ := Finset.mem_filter.1 hZ
    obtain ⟨h1, hB⟩ := Finset.mem_inter.1 h1
    -- `b_max > κ`
    obtain ⟨i₀, hi₀⟩ : ∃ i, m ^ (6 * η) < (sd B f i γ : ℝ) := by
      by_contra hcon
      push Not at hcon
      exact hnC (Finset.mem_filter.2 ⟨hZ, hcon 0, hcon 1⟩)
    -- hence `b_min > m^{5η}`
    have hlow : ∀ j, m ^ (5 * η) < (sd B f j γ : ℝ) := by
      intro j
      have h := hi₀.trans (hnU i₀ j)
      rw [show 6 * η = η + 5 * η by ring, ← padd] at h
      exact lt_of_mul_lt_mul_left h (pos η).le
    -- the cell box is light, hence `b_min < m^{1-2η}`
    have hprod : (sd B f 0 γ : ℝ) * sd B f 1 γ * sd B f 2 γ < m ^ (3 - 6 * η) := by
      refine lt_of_eq_of_lt ?_ h4
      rw [cbTo, Fintype.card_piFinset, Fin.prod_univ_three]
      push_cast; rfl
    obtain ⟨j₀, hj₀⟩ : ∃ j, (sd B f j γ : ℝ) < m ^ (1 - 2 * η) := by
      by_contra hcon
      push Not at hcon
      have e : m ^ (3 - 6 * η) = m ^ (1 - 2 * η) * m ^ (1 - 2 * η) * m ^ (1 - 2 * η) := by
        rw [padd, padd]; congr 1; ring
      have := mul_le_mul (mul_le_mul (hcon 0) (hcon 1) (pos _).le (Nat.cast_nonneg _)) (hcon 2)
        (pos _).le (by positivity)
      linarith
    -- and `b_max < m^{1-η}`
    have hup : ∀ i, (sd B f i γ : ℝ) < m ^ (1 - η) := by
      intro i
      calc (sd B f i γ : ℝ) < m ^ η * sd B f j₀ γ := hnU i j₀
        _ < m ^ η * m ^ (1 - 2 * η) := by have := pos η; gcongr
        _ = _ := by rw [padd]; congr 1; ring
    refine Finset.mem_coe.2 (Finset.mem_sigma.2 ⟨Finset.mem_filter.2 ⟨hVL h2, fun i => ?_⟩,
      Finset.mem_inter.2 ⟨hVL h1, Fintype.mem_piFinset.2 fun i => ?_⟩⟩)
    · rw [pinv_restr]
      exact ⟨(pmono (by linarith)).trans (hlow i).le, (hup i).le⟩
    · rw [pinv_restr]
      exact mem_preSide_self hB i
  · intro u _ v _ h
    simp only [Sigma.mk.injEq] at h
    exact eq_of_heq h.2

end Classes

/-! ### The non-malleable class -/


/-- The push-forward of the uniform distribution on `A` along `g`. -/
noncomputable def pushUnif (A : Finset Q) (hA : A.Nonempty) (g : Q → Q) : FinDist Q where
  prob z := ((A.filter (fun x => g x = z)).card : ℝ) / A.card
  nonneg z := by positivity
  sum_one := by
    have h0 : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
    rw [← Finset.sum_div, div_eq_one_iff_eq h0.ne']
    exact_mod_cast (Finset.card_eq_sum_card_fiberwise (f := g) (t := univ)
      (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))).symm

lemma pushUnif_minEntropy {A : Finset Q} (hA : A.Nonempty) {g : Q → Q} {a k : ℝ}
    (hfib : ∀ z, ((A.filter (fun x => g x = z)).card : ℝ) ≤ a) (hk : a * 2 ^ k ≤ A.card) :
    HasMinEntropy (pushUnif A hA g) k := by
  intro z
  have h0 : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  have h2 : (0 : ℝ) < 2 ^ k := by positivity
  simp only [pushUnif]
  rw [div_le_iff₀ h0, Real.rpow_neg (by norm_num), ← div_eq_inv_mul, le_div_iff₀ h2]
  exact (mul_le_mul_of_nonneg_right (hfib z) h2.le).trans hk

/-- Step (3) of the claim in the proof of Proposition C.5: if the fibres of `g`, `h` on the sources are small, the
tampered output is rarely in `T`. -/
lemma tampered_count [Nontrivial Q] [Nonempty O] {Ext : Q → Q → O} {k ε : ℝ}
    (hE : IsNMExt Ext k ε) {A C : Finset Q} (hA : A.Nonempty) (hC : C.Nonempty) {g h : Q → Q}
    {a c : ℝ} (hga : ∀ z, ((A.filter (fun x => g x = z)).card : ℝ) ≤ a)
    (hhc : ∀ z, ((C.filter (fun x => h x = z)).card : ℝ) ≤ c)
    (hAk : a * 2 ^ k ≤ A.card) (hCk : c * 2 ^ k ≤ C.card) (T : Finset O) :
    (((A ×ˢ C).filter (fun z => Ext (g z.1) (h z.2) ∈ T)).card : ℝ) ≤
      ((T.card : ℝ) / Fintype.card O + ε) * (A.card * C.card) := by
  have hA0 : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  have hC0 : (0 : ℝ) < C.card := by exact_mod_cast hC.card_pos
  have key := hE.plain (pushUnif_minEntropy hA hga hAk) (pushUnif_minEntropy hC hhc hCk) T
  have e : pr2 (pushUnif A hA g) (pushUnif C hC h) (fun x y => Ext x y ∈ T) =
      (((A ×ˢ C).filter (fun z => Ext (g z.1) (h z.2) ∈ T)).card : ℝ) / (A.card * C.card) := by
    unfold pr2 pushUnif
    have h1 : (((A ×ˢ C).filter (fun z => Ext (g z.1) (h z.2) ∈ T)).card : ℝ) =
        ∑ x, ∑ y, if Ext x y ∈ T then ((A.filter (fun s => g s = x)).card : ℝ) *
          (C.filter (fun s => h s = y)).card else 0 := by
      have h2 : ((A ×ˢ C).filter (fun z => Ext (g z.1) (h z.2) ∈ T)).card =
          ∑ p : Q × Q, (((A ×ˢ C).filter (fun z => Ext (g z.1) (h z.2) ∈ T)).filter
            (fun z => (g z.1, h z.2) = p)).card :=
        Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))
      rw [h2, Fintype.sum_prod_type]
      push_cast
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      split_ifs with hT
      · rw [← Nat.cast_mul, ← Finset.card_product]
        congr 2
        ext ⟨s, s'⟩
        simp only [Finset.mem_filter, Finset.mem_product, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨⟨h1, h2⟩, -⟩, h3, h4⟩; exact ⟨⟨h1, h3⟩, h2, h4⟩
        · rintro ⟨⟨h1, rfl⟩, h2, rfl⟩; exact ⟨⟨⟨h1, h2⟩, hT⟩, rfl, rfl⟩
      · rw [Finset.filter_eq_empty_iff.2]
        · simp
        · rintro ⟨s, s'⟩ hs h
          simp only [Prod.mk.injEq] at h
          have := (Finset.mem_filter.1 hs).2
          simp only [h.1, h.2] at this
          exact hT this
    rw [h1, Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun y _ => ?_
    split_ifs
    · field_simp
    · simp
  rw [e, div_le_iff₀ (by positivity)] at key
  exact key

/-- The claim in the proof of Proposition C.5, for a rectangle `X × Y`. The fibres of `g` on
`X` and of `h` on `Y` have at most `κ` elements, `S₀` is the size `m^{1-c/2}`, and
`κ m^{1-c} ≤ S₀`. The bound `(|𝒯|/2^ℓ)² + 2ε` is `2^{-38k} + 2ε` for the code. -/
lemma rectangle [Nontrivial Q] [Nonempty O] {Ext : Q → Q → O} {k ε : ℝ} (hε : 0 ≤ ε)
    (hE : IsNMExt Ext k ε) (T : Finset O) {X Y : Finset Q} {g h : Q → Q}
    (hgh : (∀ x ∈ X, g x ≠ x) ∨ (∀ y ∈ Y, h y ≠ y)) {κ S₀ : ℝ} (hκ : 1 ≤ κ) (hS : 0 < S₀)
    (hg : ∀ z, ((X.filter (fun x => g x = z)).card : ℝ) ≤ κ)
    (hh : ∀ z, ((Y.filter (fun y => h y = z)).card : ℝ) ≤ κ)
    (hk : κ * 2 ^ k ≤ S₀) :
    (((X ×ˢ Y).filter (fun z => Ext z.1 z.2 ∈ T ∧ Ext (g z.1) (h z.2) ∈ T)).card : ℝ) ≤
      (((T.card : ℝ) / Fintype.card O) ^ 2 + 2 * ε) * (X.card * Y.card) +
        S₀ * Fintype.card Q := by
  have hO : (0 : ℝ) < Fintype.card O := by exact_mod_cast Fintype.card_pos
  have hXQ : (X.card : ℝ) ≤ Fintype.card Q := by exact_mod_cast Finset.card_le_univ _
  have hYQ : (Y.card : ℝ) ≤ Fintype.card Q := by exact_mod_cast Finset.card_le_univ _
  set q₀ : ℝ := (T.card : ℝ) / Fintype.card O
  have hq₀1 : q₀ ≤ 1 := by
    rw [div_le_one hO]; exact_mod_cast Finset.card_le_univ _
  have hq₀ : 0 ≤ q₀ := by positivity
  have h2 : (0 : ℝ) < 2 ^ k := by positivity
  have p : 0 ≤ (X.card : ℝ) * Y.card := by positivity
  have p3 : 0 ≤ S₀ * Fintype.card Q := by positivity
  by_cases hbig : S₀ ≤ X.card ∧ S₀ ≤ Y.card
  · obtain ⟨hX, hY⟩ := hbig
    have hXn : X.Nonempty := Finset.card_pos.1 (by exact_mod_cast hS.trans_le hX)
    have hYn : Y.Nonempty := Finset.card_pos.1 (by exact_mod_cast hS.trans_le hY)
    have hk1 : (2 : ℝ) ^ k ≤ S₀ := (le_mul_of_one_le_left h2.le hκ).trans hk
    -- (2) non-malleability
    have e1 := hE.count_event (hk1.trans hX) (hk1.trans hY) hgh T T
    -- (3) the tampered output is rarely in `T`
    have e2 := tampered_count hE hXn hYn hg hh (hk.trans hX) (hk.trans hY) T
    have e3 := mul_le_mul_of_nonneg_left e2 hq₀
    have p2 : q₀ * ε * ((X.card : ℝ) * Y.card) ≤ 1 * ε * ((X.card : ℝ) * Y.card) := by gcongr
    nlinarith
  · have h1 : (((X ×ˢ Y).filter
        (fun z => Ext z.1 z.2 ∈ T ∧ Ext (g z.1) (h z.2) ∈ T)).card : ℝ) ≤ X.card * Y.card := by
      rw [← Nat.cast_mul, ← Finset.card_product]
      exact_mod_cast Finset.card_filter_le _ _
    have h3 : (X.card : ℝ) * Y.card ≤ S₀ * Fintype.card Q := by
      rw [not_and_or, not_le, not_le] at hbig
      rcases hbig with h | h
      · gcongr
      · rw [mul_comm]; gcongr
    have : 0 ≤ (q₀ ^ 2 + 2 * ε) * ((X.card : ℝ) * Y.card) := by positivity
    linarith

variable {V : Finset (Word 3 Q)} {B : Fin 3 → Finset Q} {f : Tamper 3 Q}

/-- Proposition C.5 (non-malleable class):
`|Z_C| ≤ (2^{-38k} + 2ε) |B_1||B_2| + 2 m^{1-c/2} m`. -/
theorem card_ZC [Nontrivial Q] [Nonempty O] (hV : IsLatin V) {Ext : Q → Q → O} {k ε : ℝ}
    (hε : 0 ≤ ε) (hE : IsNMExt Ext k ε) (T : Finset O)
    (hVT : ∀ γ ∈ V, Ext (γ 0) (γ 1) ∈ T) {vh κ S₀ : ℝ} (hκ : 1 ≤ κ) (hS : 0 < S₀)
    (hk : κ * 2 ^ k ≤ S₀) :
    ((ZC V B f vh κ).card : ℝ) ≤
      (((T.card : ℝ) / Fintype.card O) ^ 2 + 2 * ε) * ((B 0).card * (B 1).card) +
        2 * (S₀ * Fintype.card Q) := by
  classical
  -- `X₀ = small 0` and `Y₀ = small 1`
  set small : Fin 3 → Finset Q := fun i =>
    (B i).filter (fun x => ((preSide B f i (f i x)).card : ℝ) ≤ κ)
  set mv : Fin 3 → Finset Q := fun i => (small i).filter (fun x => f i x ≠ x)
  set fx : Finset Q := (small 0).filter (fun x => f 0 x = x)
  have hsm : ∀ i z, (((small i).filter (fun x => f i x = z)).card : ℝ) ≤ κ := by
    intro i z
    by_cases hne : ((small i).filter (fun x => f i x = z)).Nonempty
    · obtain ⟨y, hy⟩ := hne
      obtain ⟨hy1, rfl⟩ := Finset.mem_filter.1 hy
      refine le_trans ?_ (Finset.mem_filter.1 hy1).2
      norm_cast
      refine Finset.card_le_card fun x hx => ?_
      obtain ⟨hx, hx2⟩ := Finset.mem_filter.1 hx
      exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hx).1, hx2⟩
    · rw [Finset.not_nonempty_iff_eq_empty.1 hne]; simp; linarith
  have hsub : ∀ i (A : Finset Q), A ⊆ small i → ∀ z,
      ((A.filter (fun x => f i x = z)).card : ℝ) ≤ κ := fun i A hA z =>
    le_trans (by exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ hA)) (hsm i z)
  have r1 := rectangle (g := f 0) (h := f 1) hε hE T (X := mv 0) (Y := small 1)
    (Or.inl fun x hx => (Finset.mem_filter.1 hx).2) hκ hS
    (hsub 0 _ (Finset.filter_subset _ _)) (hsub 1 _ (Finset.Subset.refl _)) hk
  have r2 := rectangle (g := f 0) (h := f 1) hε hE T (X := fx) (Y := mv 1)
    (Or.inr fun x hx => (Finset.mem_filter.1 hx).2) hκ hS
    (hsub 0 _ (Finset.filter_subset _ _)) (hsub 1 _ (Finset.filter_subset _ _)) hk
  set G : Finset Q → Finset Q → Finset (Q × Q) := fun X Y =>
    (X ×ˢ Y).filter (fun z => Ext z.1 z.2 ∈ T ∧ Ext (f 0 z.1) (f 1 z.2) ∈ T) with hG
  -- the injection into the two rectangles
  have hinj : (ZC V B f vh κ).card ≤ (G (mv 0) (small 1) ∪ G fx (mv 1)).card := by
    refine Finset.card_le_card_of_injOn (fun u => (u 0, u 1)) ?_ ?_
    · intro γ hγ
      obtain ⟨hZ, hb0, hb1⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hγ)
      obtain ⟨h1, h2, h3, -⟩ := Finset.mem_filter.1 hZ
      obtain ⟨h1, hB⟩ := Finset.mem_inter.1 h1
      have hB := Fintype.mem_piFinset.1 hB
      have hT : Ext (γ 0) (γ 1) ∈ T ∧ Ext (f 0 (γ 0)) (f 1 (γ 1)) ∈ T := ⟨hVT γ h1, hVT _ h2⟩
      have s0 : γ 0 ∈ small 0 := Finset.mem_filter.2 ⟨hB 0, hb0⟩
      have s1 : γ 1 ∈ small 1 := Finset.mem_filter.2 ⟨hB 1, hb1⟩
      rw [Finset.mem_coe, Finset.mem_union]
      by_cases h0 : f 0 (γ 0) = γ 0
      · right
        have h1' : f 1 (γ 1) ≠ γ 1 := fun h =>
          h3 (hV _ h2 _ h1 0 1 (by decide) h0 h)
        exact Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨s0, h0⟩,
          Finset.mem_filter.2 ⟨s1, h1'⟩⟩, hT⟩
      · left
        exact Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨s0, h0⟩, s1⟩, hT⟩
    · intro u hu v hv h
      simp only [Prod.mk.injEq] at h
      have mV : ∀ w ∈ (ZC V B f vh κ : Set (Word 3 Q)), w ∈ V := fun w hw =>
        (Finset.mem_inter.1 (Finset.mem_filter.1 (Finset.mem_filter.1
          (Finset.mem_coe.1 hw)).1).1).1
      exact hV u (mV u hu) v (mV v hv) 0 1 (by decide) h.1 h.2
  have hsz : ((mv 0).card : ℝ) * (small 1).card + fx.card * (mv 1).card ≤
      (B 0).card * (B 1).card := by
    have a1 : (mv 0).card + fx.card ≤ (B 0).card := by
      rw [← Finset.card_union_of_disjoint]
      · exact Finset.card_le_card (Finset.union_subset
          ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
          ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)))
      · rw [Finset.disjoint_left]
        intro x hx hx'
        exact (Finset.mem_filter.1 hx).2 (Finset.mem_filter.1 hx').2
    have a2 : (small 1).card ≤ (B 1).card := Finset.card_le_card (Finset.filter_subset _ _)
    have a3 : (mv 1).card ≤ (B 1).card :=
      (Finset.card_le_card (Finset.filter_subset _ _)).trans a2
    have : (mv 0).card * (small 1).card + fx.card * (mv 1).card ≤
        (B 0).card * (B 1).card := by
      calc _ ≤ (mv 0).card * (B 1).card + fx.card * (B 1).card := by gcongr
        _ = ((mv 0).card + fx.card) * (B 1).card := by ring
        _ ≤ _ := by gcongr
    exact_mod_cast this
  have hcard : ((ZC V B f vh κ).card : ℝ) ≤
      (G (mv 0) (small 1)).card + (G fx (mv 1)).card := by
    exact_mod_cast hinj.trans (Finset.card_union_le _ _)
  have hq : 0 ≤ ((T.card : ℝ) / Fintype.card O) ^ 2 + 2 * ε := by positivity
  have := mul_le_mul_of_nonneg_left hsz hq
  simp only [hG] at hcard
  linarith

end Explicit

end Cnmc
