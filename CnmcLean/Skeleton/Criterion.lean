/-
# The criterion (Section 3.3, Theorem 3.8; proof in Appendix B.1)
-/
import CnmcLean.Skeleton.Counting

open Finset

namespace Cnmc

/-- The error of Theorem 3.8 is monotone in `ε₀` and in `θ₊`. -/
lemma error_mono {K r e e' θ θ' q : ℝ} (hK : 0 ≤ K) (hr : 0 ≤ r) (he : 0 ≤ e) (hee : e ≤ e')
    (hθ : θ ≤ θ') (hθ0 : 0 ≤ θ') (hq : 0 ≤ q) (h1 : K * e' < 1) :
    K * (r + (q + 2) * e + q * θ) / (1 - K * e) ≤
      K * (r + (q + 2) * e' + q * θ') / (1 - K * e') := by
  have h2 : 0 < 1 - K * e' := by linarith
  have h3 : 0 ≤ e' := he.trans hee
  gcongr

section Projections

variable {t : ℕ} {Q : Type*} [Fintype Q] [DecidableEq Q]

set_option linter.unusedSectionVars false

/-- The projection `X_T = ∏_{i ∈ T} X_i` of a box, as a set of functions `T → Q`. -/
abbrev prj (T : Finset (Fin t)) (X : Fin t → Finset Q) : Finset ((i : T) → Q) :=
  Fintype.piFinset (fun i : T => X i)

lemma card_prj (T : Finset (Fin t)) (X : Fin t → Finset Q) :
    ((prj T X).card : ℝ) = ∏ i ∈ T, ((X i).card : ℝ) := by
  rw [Fintype.card_piFinset, Nat.cast_prod]
  exact Finset.prod_coe_sort T (fun i => ((X i).card : ℝ))

/-- `|X| ≤ N · |X_T|` when `T = [t] ∖ {j}`. -/
lemma card_box_le_prj (X : Fin t → Finset Q) (j : Fin t) :
    ((box X).card : ℝ) ≤ Fintype.card Q * (prj (univ.erase j) X).card := by
  rw [card_prj, Fintype.card_piFinset, Nat.cast_prod,
    ← Finset.mul_prod_erase univ (fun i => ((X i).card : ℝ)) (Finset.mem_univ j)]
  gcongr
  exact_mod_cast Finset.card_le_univ _

/-- A `(t-1)`-subset of `[t]` omits exactly one coordinate. -/
lemma eq_erase_of_card (T : Finset (Fin t)) (hT : T.card = t - 1) (ht : 1 ≤ t) :
    ∃ j, T = univ.erase j := by
  have h1 : (univ \ T).card = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ T), Finset.card_univ, Fintype.card_fin, hT]
    omega
  obtain ⟨j, hj⟩ := Finset.card_eq_one.1 h1
  refine ⟨j, ?_⟩
  ext i
  simp only [Finset.mem_erase, Finset.mem_univ, and_true]
  constructor
  · rintro hi rfl
    have : i ∈ univ \ T := by rw [hj]; exact Finset.mem_singleton_self i
    exact (Finset.mem_sdiff.1 this).2 hi
  · intro hi
    by_contra hiT
    have : i ∈ univ \ T := Finset.mem_sdiff.2 ⟨Finset.mem_univ i, hiT⟩
    rw [hj, Finset.mem_singleton] at this
    exact hi this

/-- The box `B^a`, where the index `a` of a cell is the answer of the oracle: `none` stands for
`same`, and `some γ̃` for `γ̃`. -/
def cellBox (B : Fin t → Finset Q) (f : Tamper t Q) : Option (Word t Q) → Fin t → Finset Q
  | none => fixSide B f
  | some w => fun i => preSide B f i (w i)

/-- The cell with index `a`: the box `B^same`, or `B^{γ̃} ∖ {γ̃}`. -/
def cell (B : Fin t → Finset Q) (f : Tamper t Q) : Option (Word t Q) → Finset (Word t Q)
  | none => cbSame B f
  | some w => (cbTo B f w).erase w

lemma cellBox_subset (B : Fin t → Finset Q) (f : Tamper t Q) (a : Option (Word t Q)) (i : Fin t) :
    cellBox B f a i ⊆ B i := by
  cases a
  · exact fixSide_subset i
  · exact preSide_subset i _

lemma cell_subset (B : Fin t → Finset Q) (f : Tamper t Q) (a : Option (Word t Q)) :
    cell B f a ⊆ box (cellBox B f a) := by
  cases a
  · exact subset_rfl
  · exact Finset.erase_subset _ _

/-- "(H2), heavy cells" in the proof of Theorem 3.8: the hypothesis of Lemma 3.7 for the heavy boxes
`B^a`, `a ∈ I`, that is `(1-η_h) ∑_{a ∈ I} |B^a_T| ≤ |B_T|`, with `η_h = m/v_h`. -/
lemma heavy_proj_bound (B : Fin t → Finset Q) (f : Tamper t Q) (V : Finset (Word t Q))
    (T : Finset (Fin t)) (j : Fin t) (hT : T = univ.erase j)
    (hD : Set.InjOn (fun q : Word t Q => fun i : T => q i) (V : Set (Word t Q)))
    {vh : ℝ} (hvh : (Fintype.card Q : ℝ) < vh) (I : Finset (Option (Word t Q)))
    (hI : I ⊆ Finset.insertNone V) (hheavy : ∀ a ∈ I, vh ≤ ((box (cellBox B f a)).card : ℝ)) :
    (1 - Fintype.card Q / vh) * ∑ a ∈ I, ∏ i ∈ T, ((cellBox B f a i).card : ℝ)
      ≤ ∏ i ∈ T, ((B i).card : ℝ) := by
  classical
  subst hT
  set T : Finset (Fin t) := univ.erase j with hTdef
  set η : ℝ := (Fintype.card Q : ℝ) / vh
  have hvh0 : 0 < vh := lt_of_le_of_lt (Nat.cast_nonneg _) hvh
  have hη0 : 0 ≤ η := div_nonneg (Nat.cast_nonneg _) hvh0.le
  have hη1 : 0 ≤ 1 - η := by
    have : η < 1 := (div_lt_one hvh0).2 hvh
    linarith
  let π : Word t Q → ((i : T) → Q) := fun q i => q i
  -- the sets `B^same_T` and `B^{γ̃}_T ∖ {γ̃_T}`
  let A : Option (Word t Q) → Finset ((i : T) → Q) := fun a =>
    match a with
    | none => prj T (fixSide B f)
    | some w => (prj T (fun i => preSide B f i (w i))).erase (π w)
  have hAsub : ∀ a, A a ⊆ prj T (cellBox B f a) := by
    intro a
    cases a
    · exact subset_rfl
    · exact Finset.erase_subset _ _
  have hAB : ∀ a, A a ⊆ prj T B := fun a g hg => Fintype.mem_piFinset.2 fun i =>
    cellBox_subset B f a i (Fintype.mem_piFinset.1 (hAsub a hg) i)
  -- they are pairwise disjoint
  have hsame : ∀ w, Disjoint (A none) (A (some w)) := by
    intro w
    rw [Finset.disjoint_left]
    intro g hg0 hg
    apply Finset.ne_of_mem_erase hg
    funext i
    have := (cellSides B f i).2.2 (w i) (Finset.mem_inter.2 ⟨Fintype.mem_piFinset.1 hg0 i,
      Fintype.mem_piFinset.1 (Finset.mem_of_mem_erase hg) i⟩)
    exact Finset.mem_singleton.1 this
  have hdisj : (I : Set (Option (Word t Q))).PairwiseDisjoint A := by
    intro a ha a' ha' hne
    simp only [Function.onFun]
    rcases a with _ | w <;> rcases a' with _ | w'
    · exact absurd rfl hne
    · exact hsame w'
    · exact (hsame w).symm
    · have hwV : w ∈ V := Finset.some_mem_insertNone.1 (hI ha)
      have hwV' : w' ∈ V := Finset.some_mem_insertNone.1 (hI ha')
      have hπ : π w ≠ π w' := fun h => hne (congrArg some (hD hwV hwV' h))
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hπ
      rw [Finset.disjoint_left]
      intro g hg hg'
      exact Finset.disjoint_left.1 ((cellSides B f i).1 (w i) (w' i) hi)
        (Fintype.mem_piFinset.1 (Finset.mem_of_mem_erase hg) i)
        (Fintype.mem_piFinset.1 (Finset.mem_of_mem_erase hg') i)
  have hcount : ∑ a ∈ I, ((A a).card : ℝ) ≤ (prj T B).card := by
    have := Finset.card_le_card (Finset.biUnion_subset.2 fun a (_ : a ∈ I) => hAB a)
    rw [Finset.card_biUnion hdisj] at this
    exact_mod_cast this
  -- each of them has at least `(1-η_h)|B^a_T|` elements
  have hlow : ∀ a ∈ I, (1 - η) * ∏ i ∈ T, ((cellBox B f a i).card : ℝ) ≤ (A a).card := by
    intro a ha
    rw [← card_prj]
    rcases a with _ | w
    · exact mul_le_of_le_one_left (Nat.cast_nonneg _) (by linarith)
    · set P := prj T (cellBox B f (some w))
      have hbox := card_box_le_prj (cellBox B f (some w)) j
      have h1 : 1 ≤ η * P.card := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hvh0, one_mul]
        exact (hheavy _ ha).trans hbox
      have h2 : (P.card : ℝ) ≤ (A (some w)).card + 1 := by
        have : P.card ≤ (P.erase (π w)).card + 1 := by
          have := Finset.pred_card_le_card_erase (s := P) (a := π w); omega
        exact_mod_cast this
      linarith
  rw [Finset.mul_sum]
  exact (Finset.sum_le_sum hlow).trans (hcount.trans (card_prj T B).le)

/-- A point of `B` lies in the cell `A_a` exactly if `a` is its answer. -/
lemma mem_cell {B : Fin t → Finset Q} {f : Tamper t Q} {a : Option (Word t Q)} {c : Word t Q} :
    c ∈ cell B f a ↔ c ∈ box B ∧ a = if f.apply c = c then none else some (f.apply c) := by
  cases a with
  | none =>
    change c ∈ cbSame B f ↔ _
    rw [mem_cbSame]
    split_ifs with h <;> simp [h]
  | some w =>
    change c ∈ (cbTo B f w).erase w ↔ _
    rw [Finset.mem_erase, mem_cbTo]
    split_ifs with h
    · simp only [reduceCtorEq, and_false, iff_false]
      rintro ⟨h1, -, h2⟩
      exact h1 (h ▸ h2)
    · simp only [Option.some.injEq]
      constructor
      · rintro ⟨-, h1, h2⟩; exact ⟨h1, h2.symm⟩
      · rintro ⟨h1, rfl⟩; exact ⟨fun h' => h h'.symm, h1, rfl⟩

lemma cell_disjoint {B : Fin t → Finset Q} {f : Tamper t Q} {a a' : Option (Word t Q)}
    (h : a ≠ a') : Disjoint (cell B f a) (cell B f a') := by
  rw [Finset.disjoint_left]
  intro c hc hc'
  exact h ((mem_cell.1 hc).2.trans (mem_cell.1 hc').2.symm)

end Projections

namespace Decoder

variable {t : ℕ} {Q M : Type} [Fintype Q] [DecidableEq Q] [Fintype M] [DecidableEq M]
  (C : Decoder t Q M)

/-- The set `Z'(B, f)` of (LC): the points `γ ∈ Γ ∩ B` with `f(γ) = γ` and `B^same` light, or
`f(γ) ∈ Γ ∖ {γ}` and `B^{f(γ)}` light. -/
noncomputable def lightSet (vh : ℝ) (B : Fin t → Finset Q) (f : Tamper t Q) :
    Finset (Word t Q) :=
  (C.valid ∩ box B).filter (fun c =>
    (f.apply c = c ∧ ((cbSame B f).card : ℝ) < vh) ∨
    (f.apply c ∈ C.valid ∧ f.apply c ≠ c ∧ ((cbTo B f (f.apply c)).card : ℝ) < vh))

/-- If the box `B^a` is light, then the codewords in the cell `A_a` all lie in `Z'(B, f)`. -/
lemma light_cell_subset {vh : ℝ} {B : Fin t → Finset Q} {f : Tamper t Q} {a : Option (Word t Q)}
    (ha : a ∈ Finset.insertNone C.valid) (hl : ¬ vh ≤ ((box (cellBox B f a)).card : ℝ)) :
    C.valid ∩ cell B f a ⊆ C.lightSet vh B f := by
  intro c hc
  obtain ⟨hcV, hc⟩ := Finset.mem_inter.1 hc
  obtain ⟨hcB, rfl⟩ := mem_cell.1 hc
  refine Finset.mem_filter.2 ⟨Finset.mem_inter.2 ⟨hcV, hcB⟩, ?_⟩
  by_cases h : f.apply c = c
  · simp only [h, ite_true] at hl
    exact Or.inl ⟨h, not_le.1 hl⟩
  · simp only [h, ite_false] at hl ha
    exact Or.inr ⟨Finset.some_mem_insertNone.1 ha, h, not_le.1 hl⟩

/-- "(H2), heavy and light cells" in the proof of Theorem 3.8: the cells outside `I`, that is those
with a light box, are disjoint subsets of `Z'`. -/
lemma light_cells (vh : ℝ) (B : Fin t → Finset Q) (f : Tamper t Q) :
    ∑ a ∈ (Finset.insertNone C.valid).filter (fun a => ¬ vh ≤ ((box (cellBox B f a)).card : ℝ)),
      C.wt (cell B f a) ≤ C.wt (C.lightSet vh B f) := by
  classical
  unfold wt
  rw [← Finset.sum_div, ← Nat.cast_sum, ← Finset.card_biUnion fun a _ a' _ h =>
    (cell_disjoint h).mono Finset.inter_subset_right Finset.inter_subset_right]
  gcongr
  refine Finset.biUnion_subset.2 fun a ha => Finset.subset_inter Finset.inter_subset_left ?_
  exact C.light_cell_subset (Finset.mem_filter.1 ha).1 (Finset.mem_filter.1 ha).2

/-- (BAL) controls the self-destruct parts, as in the proof of Theorem 3.8. Let `B ⊆ K` be a heavy
box, and let `Z'` be the set of (LC). Then
`imb(Γ ∩ B^⊥) ≤ ((2 + 1/v_h) δ_bal + 1/(p v_h)) p|B| + |Z'|`. -/
lemma imb_cellBot (hΓ : C.valid.Nonempty) (K : Fin t → Finset Q) {vh p δb : ℝ} (hvh : 0 < vh)
    (hp : 0 < p) (hδb : 0 ≤ δb)
    (hBAL : ∀ X : Fin t → Finset Q, (∀ i, X i ⊆ K i) → vh ≤ ((box X).card : ℝ) →
      C.imb (C.valid ∩ box X) ≤ δb * p * (box X).card)
    {B : Fin t → Finset Q} (hB : ∀ i, B i ⊆ K i) (hh : vh ≤ ((box B).card : ℝ)) (f : Tamper t Q) :
    C.imb (C.valid ∩ C.cellBot (box B) f) ≤
      ((2 + 1 / vh) * δb + 1 / (p * vh)) * (p * (box B).card) + (C.lightSet vh B f).card := by
  classical
  -- the set `ℐ` of the indices of the heavy cells, and the number `c_h`
  set I := (Finset.insertNone C.valid).filter (fun a => vh ≤ ((box (cellBox B f a)).card : ℝ))
  set J := (Finset.insertNone C.valid).filter (fun a => ¬ vh ≤ ((box (cellBox B f a)).card : ℝ))
  set I' := I.filter (fun a => a ≠ none)
  set ch : ℝ := (I'.card : ℝ) with hch
  have hch0 : 0 ≤ ch := Nat.cast_nonneg _
  have hsub : ∀ a i, cellBox B f a i ⊆ B i := fun a => cellBox_subset B f a
  have hchB : ch ≤ (box B).card / vh := by
    rw [le_div_iff₀ hvh]
    calc ch * vh = ∑ a ∈ I', vh := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ a ∈ I', ((box (cellBox B f a)).card : ℝ) :=
          Finset.sum_le_sum fun a ha => (Finset.mem_filter.1 (Finset.mem_filter.1 ha).1).2
      _ = (I'.biUnion fun a => box (cellBox B f a)).card := by
          rw [Finset.card_biUnion]
          · push_cast; rfl
          · intro a ha a' ha' hne
            obtain ⟨w, rfl⟩ := Option.ne_none_iff_exists'.1 (Finset.mem_filter.1 ha).2
            obtain ⟨w', rfl⟩ := Option.ne_none_iff_exists'.1 (Finset.mem_filter.1 ha').2
            refine Finset.disjoint_left.2 fun c hc hc' => ?_
            have e1 := (mem_cbTo.1 hc).2
            have e2 := (mem_cbTo.1 hc').2
            exact hne (congrArg some (e1.symm.trans e2))
      _ ≤ (box B).card := by
          exact_mod_cast Finset.card_le_card (Finset.biUnion_subset.2 fun a _ =>
            Fintype.piFinset_subset _ _ (hsub a))
  have hone : ∑ a ∈ I, (if a ≠ none then (1 : ℝ) else 0) = ch := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  -- `B^a` and `A_a` differ by at most one point
  have hcell : ∀ a, (cellBox B f a |> box) \ cell B f a ⊆
      (match a with | none => ∅ | some w => {w}) := by
    intro a c hc
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hc
    cases a with
    | none => exact absurd h1 h2
    | some w =>
      by_contra hcw
      exact h2 (Finset.mem_erase.2 ⟨fun e => hcw (Finset.mem_singleton.2 e), h1⟩)
  have hdiff : ∀ a, ((box (cellBox B f a) \ cell B f a).card : ℝ) ≤
      if a ≠ none then (1 : ℝ) else 0 := by
    intro a
    have h := Finset.card_le_card (hcell a)
    cases a with
    | none => simpa using h
    | some w => simp only [ne_eq, reduceCtorEq, not_false_eq_true, ite_true]
                exact_mod_cast h
  -- the decomposition of `Γ ∩ B`: the self-destruct part is what remains without the cells
  have hdec : C.valid ∩ C.cellBot (box B) f = (C.valid ∩ box B) \
      (Finset.insertNone C.valid).biUnion fun a => C.valid ∩ cell B f a := by
    ext c
    simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_biUnion, cellBot, Finset.mem_filter,
      mem_cell]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      refine ⟨⟨h1, h2⟩, ?_⟩
      rintro ⟨a, ha, -, -, h5⟩
      rw [ite_eq_right h3] at h5
      rw [h5] at ha
      exact h4 (Finset.some_mem_insertNone.1 ha)
    · rintro ⟨⟨h1, h2⟩, h3⟩
      have h4 : f.apply c ≠ c := fun h =>
        h3 ⟨none, Finset.none_mem_insertNone, h1, h2, (ite_eq_left h).symm⟩
      exact ⟨h1, h2, h4, fun h =>
        h3 ⟨some (f.apply c), Finset.some_mem_insertNone.2 h, h1, h2, (ite_eq_right h4).symm⟩⟩
  -- one heavy cell
  have hone' : ∀ a ∈ I, C.imb (C.valid ∩ cell B f a) ≤
      δb * p * (box (cellBox B f a)).card + if a ≠ none then (1 : ℝ) else 0 := by
    intro a ha
    have e : C.valid ∩ cell B f a = (C.valid ∩ box (cellBox B f a)) \
        (C.valid ∩ (box (cellBox B f a) \ cell B f a)) := by
      ext c
      have := @cell_subset _ _ _ _ B f a c
      simp only [Finset.mem_inter, Finset.mem_sdiff]; tauto
    have h1 := C.imb_sdiff (Finset.inter_subset_inter (subset_refl C.valid)
      (Finset.sdiff_subset (s := box (cellBox B f a)) (t := cell B f a)))
    rw [← e] at h1
    have h2 := hBAL _ (fun i => (hsub a i).trans (hB i)) (Finset.mem_filter.1 ha).2
    have h3 : C.imb (C.valid ∩ (box (cellBox B f a) \ cell B f a)) ≤
        (box (cellBox B f a) \ cell B f a).card :=
      (C.imb_le_card Finset.inter_subset_left).trans
        (by exact_mod_cast Finset.card_le_card Finset.inter_subset_right)
    linarith [hdiff a]
  -- the sizes of the heavy cells
  have hsz : ∑ a ∈ I, ((box (cellBox B f a)).card : ℝ) ≤ (box B).card + ch := by
    have h1 : ∑ a ∈ I, ((cell B f a).card : ℝ) ≤ (box B).card := by
      rw [← Nat.cast_sum, ← Finset.card_biUnion fun a _ a' _ h => cell_disjoint h]
      exact_mod_cast Finset.card_le_card (Finset.biUnion_subset.2 fun a _ c hc =>
        (mem_cell.1 hc).1)
    calc _ ≤ ∑ a ∈ I, (((cell B f a).card : ℝ) + if a ≠ none then (1 : ℝ) else 0) := by
          refine Finset.sum_le_sum fun a _ => ?_
          have h2 := Finset.card_sdiff_add_card_eq_card (cell_subset B f a)
          have h3 : ((box (cellBox B f a)).card : ℝ) =
              (box (cellBox B f a) \ cell B f a).card + (cell B f a).card := by
            exact_mod_cast h2.symm
          linarith [hdiff a]
      _ ≤ _ := by rw [Finset.sum_add_distrib, hone]; linarith
  have hheavy : ∑ a ∈ I, C.imb (C.valid ∩ cell B f a) ≤ δb * p * ((box B).card + ch) + ch := by
    calc _ ≤ ∑ a ∈ I, (δb * p * (box (cellBox B f a)).card + if a ≠ none then (1 : ℝ) else 0) :=
          Finset.sum_le_sum hone'
      _ = δb * p * ∑ a ∈ I, ((box (cellBox B f a)).card : ℝ) + ch := by
          rw [Finset.sum_add_distrib, hone, Finset.mul_sum]
      _ ≤ _ := by gcongr
  -- the set `Y'` of the codewords in the light cells
  set Y' : Finset (Word t Q) := J.biUnion fun a => C.valid ∩ cell B f a with hY'
  have hlight : C.imb Y' ≤ (C.lightSet vh B f).card := by
    refine (C.imb_le_card (Finset.biUnion_subset.2 fun a _ => Finset.inter_subset_left)).trans ?_
    exact_mod_cast Finset.card_le_card (Finset.biUnion_subset.2 fun a ha =>
      C.light_cell_subset (Finset.mem_filter.1 ha).1 (Finset.mem_filter.1 ha).2)
  -- Lemma 3.6: we remove `Y'` (index `none`) and the heavy cells (index `some a`) from `Γ ∩ B`
  set g : Option (Option (Word t Q)) → Finset (Word t Q) := fun o =>
    o.elim Y' fun a => C.valid ∩ cell B f a with hg
  have hcB : ∀ a, C.valid ∩ cell B f a ⊆ C.valid ∩ box B := fun a c hc =>
    Finset.mem_inter.2 ⟨(Finset.mem_inter.1 hc).1, (mem_cell.1 (Finset.mem_inter.1 hc).2).1⟩
  have hcd : ∀ {a a'}, a ≠ a' → Disjoint (C.valid ∩ cell B f a) (C.valid ∩ cell B f a') :=
    fun h => (cell_disjoint h).mono Finset.inter_subset_right Finset.inter_subset_right
  have hYd : ∀ a ∈ I, Disjoint Y' (C.valid ∩ cell B f a) := fun a ha =>
    (Finset.disjoint_biUnion_left _ _ _).2 fun a' ha' => hcd fun e =>
      (Finset.mem_filter.1 ha').2 (e ▸ (Finset.mem_filter.1 ha).2)
  have h1 := C.imb_sdiff_biUnion (Finset.insertNone I) g (C.valid ∩ box B)
    (by
      rintro (_ | a) _
      · exact Finset.biUnion_subset.2 fun a _ => hcB a
      · exact hcB a)
    (by
      rintro (_ | a) ha (_ | a') ha' hne
      · exact absurd rfl hne
      · exact hYd a' (Finset.some_mem_insertNone.1 ha')
      · exact (hYd a (Finset.some_mem_insertNone.1 ha)).symm
      · exact hcd fun e => hne (congrArg some e))
  have hU : (Finset.insertNone I).biUnion g =
      (Finset.insertNone C.valid).biUnion fun a => C.valid ∩ cell B f a := by
    ext c
    simp only [Finset.mem_biUnion, hg]
    constructor
    · rintro ⟨_ | a, ha, hc⟩
      · obtain ⟨a, ha, hc⟩ := Finset.mem_biUnion.1 hc
        exact ⟨a, (Finset.mem_filter.1 ha).1, hc⟩
      · exact ⟨a, (Finset.mem_filter.1 (Finset.some_mem_insertNone.1 ha)).1, hc⟩
    · rintro ⟨a, ha, hc⟩
      by_cases hh' : vh ≤ ((box (cellBox B f a)).card : ℝ)
      · exact ⟨some a, Finset.some_mem_insertNone.2 (Finset.mem_filter.2 ⟨ha, hh'⟩), hc⟩
      · exact ⟨none, Finset.none_mem_insertNone,
          Finset.mem_biUnion.2 ⟨a, Finset.mem_filter.2 ⟨ha, hh'⟩, hc⟩⟩
  rw [hU, ← hdec, Finset.sum_insertNone] at h1
  simp only [hg, Option.elim_none, Option.elim_some] at h1
  have h4 := hBAL B hB hh
  calc _ ≤ δb * p * (box B).card + (δb * p * ((box B).card + ch) + ch) +
        (C.lightSet vh B f).card := by linarith
    _ ≤ δb * p * (box B).card + (δb * p * ((box B).card + (box B).card / vh) +
        (box B).card / vh) + (C.lightSet vh B f).card := by gcongr
    _ = _ := by field_simp; ring

/-- Theorem 3.8 (criterion). `K` is a box that contains `Γ`. A box is heavy if its volume is at
least `v_h`, and light otherwise. -/
theorem criterion (C : Decoder t Q M) (ht : 3 ≤ t) (hQ : 2 ≤ Fintype.card Q)
    (hΓ : C.valid.Nonempty) (K : Fin t → Finset Q) (hK : C.valid ⊆ box K)
    {τ vh p δE δU δb yabs : ℝ}
    (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hvh : (Fintype.card Q : ℝ) < vh) (hp : 0 < p)
    (hδE : 0 ≤ δE) (hδE1 : δE < 1) (hδU : 0 ≤ δU) (hδb : 0 ≤ δb) (hy : 0 ≤ yabs)
    (hMε : Fintype.card M * (((2 + 1 / vh) * δb + 1 / (p * vh)) / (1 - δE) +
      yabs / (τ * C.valid.card)) < 1)
    (hD : ∀ T : Finset (Fin t), T.card = t - 1 →
      Set.InjOn (fun c : Word t Q => fun i : T => c i) (C.valid : Set (Word t Q)))
    (hUH : ∀ X : Fin t → Finset Q, (∀ i, X i ⊆ K i) → vh ≤ (box X).card →
      ((C.valid ∩ box X).card : ℝ) ≤ (1 + δU) * p * (box X).card)
    (hE : ∀ B : Fin t → Finset Q, (∀ i, B i ⊆ K i) →
      τ * C.valid.card ≤ (C.valid ∩ box B).card →
      (1 - δE) * p * (box B).card ≤ (C.valid ∩ box B).card)
    (hBAL : ∀ X : Fin t → Finset Q, (∀ i, X i ⊆ K i) → vh ≤ (box X).card →
      C.imb (C.valid ∩ box X) ≤ δb * p * (box X).card)
    (hLC : ∀ B : Fin t → Finset Q, (∀ i, B i ⊆ K i) →
      τ * C.valid.card ≤ (C.valid ∩ box B).card → ∀ f : Tamper t Q,
      ((C.lightSet vh B f).card : ℝ) ≤ yabs) :
    let ε₀ : ℝ := ((2 + 1 / vh) * δb + 1 / (p * vh)) / (1 - δE) + yabs / (τ * C.valid.card)
    let θ₀ : ℝ := (1 + δU) / ((1 - δE) * (1 - Fintype.card Q / vh)) - 1
    let θp : ℝ := θ₀ + (yabs + 2) / (τ * C.valid.card)
    ∃ h : ∀ m, (C.cls m).Nonempty, ∀ q : ℕ, (C.code h).IsSecure .superStrong q
      (Fintype.card M * (τ ^ (1 / (t : ℝ)) + (q + 2) * ε₀ + q * θp) /
        (1 - Fintype.card M * ε₀)) := by
  classical
  intro ε₀ θ₀ θp
  obtain ⟨c₀, hc₀⟩ := id hΓ
  obtain ⟨m₀, -⟩ := C.mem_valid.1 hc₀
  have : Nonempty M := ⟨m₀⟩
  set α : ℝ := ((t : ℝ) - 1) / t with hα
  have ht' : (3 : ℝ) ≤ t := by exact_mod_cast ht
  have hα0 : 0 < α := div_pos (by linarith) (by linarith)
  have hα1 : α < 1 := (div_lt_one (by linarith)).2 (by linarith)
  have h1α : 1 - α = 1 / (t : ℝ) := by
    simp only [hα]; field_simp; ring
  have hV0 : (0 : ℝ) < C.valid.card := by exact_mod_cast hΓ.card_pos
  have hvh0 : 0 < vh := lt_of_le_of_lt (Nat.cast_nonneg _) hvh
  set ηh : ℝ := (Fintype.card Q : ℝ) / vh with hηh
  have hη0 : 0 ≤ ηh := div_nonneg (Nat.cast_nonneg _) hvh0.le
  have hη1 : 0 < 1 - ηh := by
    have : ηh < 1 := (div_lt_one hvh0).2 hvh
    linarith
  have hdE : 0 < 1 - δE := by linarith
  have hτV : 0 < τ * C.valid.card := by positivity
  have hε₀ : 0 ≤ ε₀ := by positivity
  replace hMε : Fintype.card M * ε₀ < 1 := hMε
  -- `y_abs < τ|Γ|`, since `|ℳ| ε₀ < 1`
  have hyτ : yabs < τ * C.valid.card := by
    have h1 : (1 : ℝ) ≤ Fintype.card M := by exact_mod_cast Fintype.card_pos
    have h2 : ε₀ < 1 := (le_mul_of_one_le_left hε₀ h1).trans_lt hMε
    have h3 : yabs / (τ * C.valid.card) ≤ ε₀ := le_add_of_nonneg_left (by positivity)
    exact (div_lt_one hτV).1 (h3.trans_lt h2)
  -- a box `B` with `|Γ ∩ B| ≥ τ|Γ|` is heavy: we apply (LC) to the identity query
  have hheavyB : ∀ B : Fin t → Finset Q, (∀ i, B i ⊆ K i) →
      τ * C.valid.card ≤ (C.valid ∩ box B).card → vh ≤ ((box B).card : ℝ) := by
    intro B hB hm
    by_contra hl
    have h1 := hLC B hB hm (fun _ x => x)
    have h2 : C.lightSet vh B (fun _ x => x) = C.valid ∩ box B := by
      refine Finset.filter_true_of_mem fun c _ => Or.inl ⟨rfl, ?_⟩
      have h3 : cbSame B (fun _ x => x) ⊆ box B := fun c hc => (mem_cbSame.1 hc).1
      exact lt_of_le_of_lt (by exact_mod_cast Finset.card_le_card h3) (not_le.1 hl)
    rw [h2] at h1
    linarith
  -- (BAL) implies the bound of (H1), as in the paper
  have hH1 : ∀ B : Fin t → Finset Q, (∀ i, B i ⊆ K i) →
      τ * C.valid.card ≤ (C.valid ∩ box B).card → ∀ f : Tamper t Q,
      (C.valid ∩ C.cellBot (box B) f).Nonempty →
      ((C.valid ∩ C.cellBot (box B) f).card : ℝ) * C.empSD (C.valid ∩ C.cellBot (box B) f) ≤
        ε₀ * (C.valid ∩ box B).card := by
    intro B hB hm f hne
    rw [C.card_mul_empSD hne]
    refine (C.imb_cellBot hΓ K hvh0 hp hδb hBAL hB (hheavyB B hB hm) f).trans ?_
    have h1 : p * (box B).card ≤ (C.valid ∩ box B).card / (1 - δE) := by
      rw [le_div_iff₀ hdE]; linarith [hE B hB hm]
    have h2 : (1 : ℝ) ≤ (C.valid ∩ box B).card / (τ * C.valid.card) := (one_le_div hτV).2 hm
    calc _ ≤ ((2 + 1 / vh) * δb + 1 / (p * vh)) * ((C.valid ∩ box B).card / (1 - δE)) +
          yabs * ((C.valid ∩ box B).card / (τ * C.valid.card)) := by
          have h3 := hLC B hB hm f
          have h4 : yabs ≤ yabs * ((C.valid ∩ box B).card / (τ * C.valid.card)) :=
            le_mul_of_one_le_right hy h2
          have h5 : 0 ≤ (2 + 1 / vh) * δb + 1 / (p * vh) := by positivity
          have h6 := mul_le_mul_of_nonneg_left h1 h5
          linarith
      _ = _ := by simp only [ε₀]; ring
  -- `(1-η_h)(1+θ₀) = (1+δ_U)/(1-δ_E) ≥ 1`
  set κ : ℝ := (1 + δU) / (1 - δE) with hκ
  have hκ1 : 1 ≤ κ := by rw [hκ, le_div_iff₀ hdE]; linarith
  have hθκ : 1 + θ₀ = κ * (1 / (1 - ηh)) := by
    have h1 := hη1.ne'
    have h2 := hdE.ne'
    simp only [θ₀, hκ, ← hηh]
    field_simp
    ring
  have hθ₀ : 0 ≤ θ₀ := by
    have : 1 ≤ 1 / (1 - ηh) := by rw [le_div_iff₀ hη1]; linarith
    nlinarith
  -- `Γ ≠ Σ^t`
  have hV : C.valid ≠ univ := by
    intro h
    have : Nontrivial Q := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
    obtain ⟨x, y, hxy⟩ := exists_pair_ne Q
    let i₀ : Fin t := ⟨0, by omega⟩
    have hT : (univ.erase i₀).card = t - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    have hall : ∀ c : Word t Q, c ∈ (C.valid : Set (Word t Q)) := fun c => by rw [h]; simp
    have h1 := hD _ hT (hall fun _ => x) (hall (Function.update (fun _ => x) i₀ y)) (by
      funext i
      have : (i : Fin t) ≠ i₀ := Finset.ne_of_mem_erase i.2
      simp [Function.update_of_ne this])
    have := congrFun h1 i₀
    simp only [Function.update_self] at this
    exact hxy this
  -- `ω(B) ≥ τ` means `|Γ ∩ B| ≥ τ|Γ|`
  have hwt : ∀ B : Fin t → Finset Q, τ ≤ C.wt (box B) →
      τ * C.valid.card ≤ (C.valid ∩ box B).card := fun B h => (le_div_iff₀ hV0).1 h
  set θ : ℝ := θ₀ + yabs / (τ * C.valid.card) with hθ
  have hθ0 : 0 ≤ θ := by positivity
  have hLH : LiftingHyps C K τ α ε₀ θ := by
    refine ⟨fun B hB hw f => ?_, fun B hB hw f => ?_⟩
    · -- (H1)
      by_cases hY : (C.valid ∩ C.cellBot (box B) f).Nonempty
      · right
        have := div_le_div_of_nonneg_right (hH1 B hB (hwt B hw) f hY) hV0.le
        unfold wt
        calc _ = _ := by ring
          _ ≤ _ := this
          _ = _ := by ring
      · left; exact C.wt_eq_zero hY
    · -- (H2), heavy and light cells
      set ω := C.wt (box B) with hω
      have hω0 : 0 < ω := hτ.trans_le hw
      set I := (Finset.insertNone C.valid).filter
        (fun a => vh ≤ ((box (cellBox B f a)).card : ℝ)) with hI
      have hsplit : gpot τ α (C.wt (cbSame B f)) +
          ∑ w ∈ C.valid, gpot τ α (C.wt ((cbTo B f w).erase w)) ≤
          ∑ a ∈ I, τ ^ (1 - α) * C.wt (box (cellBox B f a)) ^ α + C.wt (C.lightSet vh B f) := by
        have e : gpot τ α (C.wt (cbSame B f)) +
            ∑ w ∈ C.valid, gpot τ α (C.wt ((cbTo B f w).erase w)) =
            ∑ a ∈ Finset.insertNone C.valid, gpot τ α (C.wt (cell B f a)) := by
          rw [Finset.sum_insertNone]; rfl
        rw [e, ← Finset.sum_filter_add_sum_filter_not _
          (fun a => vh ≤ ((box (cellBox B f a)).card : ℝ))]
        refine add_le_add (Finset.sum_le_sum fun a _ => ?_)
          ((Finset.sum_le_sum fun a _ => min_le_left _ _).trans (C.light_cells vh B f))
        refine (min_le_right _ _).trans ?_
        have := C.wt_mono (cell_subset B f a)
        have := C.wt_nonneg (cell B f a)
        gcongr
      -- (H2), heavy cells
      have hproj : ∀ T : Finset (Fin t), T.card = t - 1 →
          ∑ a ∈ I, ∏ i ∈ T, ((cellBox B f a i).card : ℝ) ≤
            1 / (1 - ηh) * ∏ i ∈ T, ((B i).card : ℝ) := by
        intro T hT
        obtain ⟨j, hj⟩ := eq_erase_of_card T hT (by omega)
        rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hη1, mul_comm]
        exact heavy_proj_bound B f C.valid T j hj (hD T hT) hvh I (Finset.filter_subset _ _)
          fun a ha => (Finset.mem_filter.1 ha).2
      have hhol := holder_small_proj ht I (cellBox B f) B (by positivity) hproj
      rw [← hα] at hhol
      set A : ℝ := (1 + δU) * p / C.valid.card with hA
      have hA0 : 0 ≤ A := by positivity
      -- (E): the bracket is at most `(1-η_h)(1+θ₀)ω(B)`
      have hAB : A * (box B).card ≤ κ * ω := by
        have h1 := hE B hB (hwt B hw)
        have h2 : p * (box B).card ≤ (C.valid ∩ box B).card / (1 - δE) := by
          rw [le_div_iff₀ hdE]; linarith
        calc A * (box B).card = (1 + δU) / C.valid.card * (p * (box B).card) := by
              rw [hA]; ring
          _ ≤ (1 + δU) / C.valid.card * ((C.valid ∩ box B).card / (1 - δE)) := by gcongr
          _ = κ * ω := by rw [hκ, hω]; unfold wt; field_simp
      have hpow : (A * (box B).card) ^ α ≤ κ * ω ^ α := by
        calc (A * (box B).card) ^ α ≤ (κ * ω) ^ α :=
              Real.rpow_le_rpow (by positivity) hAB hα0.le
          _ = κ ^ α * ω ^ α := Real.mul_rpow (by linarith) hω0.le
          _ ≤ κ * ω ^ α := by
              gcongr
              calc κ ^ α ≤ κ ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hκ1 hα1.le
                _ = κ := Real.rpow_one κ
      have hτω : τ ^ (1 - α) * ω ^ α ≤ ω := by
        calc τ ^ (1 - α) * ω ^ α ≤ ω ^ (1 - α) * ω ^ α := by gcongr
          _ = ω := by rw [← Real.rpow_add hω0]; simp
      have hheavy : ∑ a ∈ I, τ ^ (1 - α) * C.wt (box (cellBox B f a)) ^ α ≤
          τ ^ (1 - α) * ω ^ α + θ₀ * ω := by
        calc ∑ a ∈ I, τ ^ (1 - α) * C.wt (box (cellBox B f a)) ^ α
            ≤ ∑ a ∈ I, τ ^ (1 - α) * (A * (box (cellBox B f a)).card) ^ α := by
              refine Finset.sum_le_sum fun a ha => ?_
              have h1 : C.wt (box (cellBox B f a)) ≤ A * (box (cellBox B f a)).card := by
                have := hUH (cellBox B f a) (fun i => (cellBox_subset B f a i).trans (hB i))
                  (Finset.mem_filter.1 ha).2
                calc C.wt (box (cellBox B f a)) ≤
                      ((1 + δU) * p * (box (cellBox B f a)).card) / C.valid.card :=
                        div_le_div_of_nonneg_right this hV0.le
                  _ = _ := by rw [hA]; ring
              have := C.wt_nonneg (box (cellBox B f a))
              gcongr
          _ = τ ^ (1 - α) * A ^ α * ∑ a ∈ I, ((box (cellBox B f a)).card : ℝ) ^ α := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [Real.mul_rpow hA0 (Nat.cast_nonneg _)]; ring
          _ ≤ τ ^ (1 - α) * A ^ α * (1 / (1 - ηh) * ((box B).card : ℝ) ^ α) := by gcongr
          _ = τ ^ (1 - α) / (1 - ηh) * (A * (box B).card) ^ α := by
              rw [Real.mul_rpow hA0 (Nat.cast_nonneg _)]; ring
          _ ≤ τ ^ (1 - α) / (1 - ηh) * (κ * ω ^ α) := by gcongr
          _ = (1 + θ₀) * (τ ^ (1 - α) * ω ^ α) := by rw [hθκ]; ring
          _ = τ ^ (1 - α) * ω ^ α + θ₀ * (τ ^ (1 - α) * ω ^ α) := by ring
          _ ≤ _ := by gcongr
      -- (H2), light cells
      have hlight : C.wt (C.lightSet vh B f) ≤ yabs / (τ * C.valid.card) * ω := by
        have h1 : C.valid ∩ C.lightSet vh B f = C.lightSet vh B f :=
          Finset.inter_eq_right.2 ((Finset.filter_subset _ _).trans Finset.inter_subset_left)
        have h2 := hLC B hB (hwt B hw) f
        calc C.wt (C.lightSet vh B f) ≤ yabs / C.valid.card := by
              unfold wt; rw [h1]; gcongr
          _ = yabs / (τ * C.valid.card) * τ := by field_simp
          _ ≤ _ := by gcongr
      refine hsplit.trans ((add_le_add hheavy hlight).trans (le_of_eq ?_))
      rw [hθ]; ring
  obtain ⟨h, hsec⟩ := C.lifting hΓ hV K hK hτ hτ1 hα0 hα1 hε₀ hθ0 hMε hLH
  refine ⟨h, fun q => ?_⟩
  have := hsec q
  have e : θ + 2 / (τ * C.valid.card) = θp := by simp only [hθ, θp]; ring
  rwa [e, h1α] at this

end Decoder

end Cnmc
