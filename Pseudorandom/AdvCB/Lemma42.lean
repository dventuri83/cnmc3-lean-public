/-
# [Li23, Lemma 4.2]: from a multi-source non-malleable extractor to a non-malleable somewhere
condenser with advice

`x = (x_1, …, x_ℓ)` has `ℓ` blocks in a finite set `B`; `E(x, α)` is the extractor applied to the
blocks with the advice `α` appended (`nmLExt(x_1 ∘ α, …, x_ℓ ∘ α)` in [Li23]), with values in `O`,
and `emb : O → B` pads the output to a block. The condenser is
`cond(x, α) = (x_1, …, x_ℓ, emb(E(x, α)))`.

The hypothesis on `E` (`ExtHyp`) is the one used in the proof of [Li23]: for independent sources
uniform on sets `S_i ⊆ B` with `|S_i| ≥ s`, every blockwise tampering function `g` and `α ≠ α'`,
`(E(Y, α), E(g(Y), α')) ≈_{ε'} (U_O, E(g(Y), α'))`. Since the advice strings differ, the blocks
`g_i(Y_i) ∘ α'` differ from `Y_i ∘ α`: the tampering has no fixed points.

This file proves the flat case with deterministic tampering, with explicit parameters
(`lemma42_flat`); `Defs.lean` reduces the general case to it.
-/
import Pseudorandom.AdvCB.Parts

open Finset

namespace AdvCB

section Lemma42

variable {ℓ : ℕ} {B A O : Type*} [Fintype B] [DecidableEq B] [Nonempty B] [Fintype O]
  [DecidableEq O]

/-- The hypothesis on the extractor (count form, `Y` uniform on `Π_i S_i`). -/
def ExtHyp (E : (Fin ℓ → B) → A → O) (s ε' : ℝ) : Prop :=
  ∀ S : Fin ℓ → Finset B, (∀ i, s ≤ #(S i)) → ∀ g : Fin ℓ → B → B, ∀ α α' : A, α ≠ α' →
    ∑ o, ∑ o', |(#((Fintype.piFinset S).filter fun y =>
        (E y α, E (fun i => g i (y i)) α') = (o, o')) : ℝ) -
      1 / (Fintype.card O : ℝ) * #((Fintype.piFinset S).filter fun y =>
        (E y α, E (fun i => g i (y i)) α').2 = o')| ≤ 2 * ε' * #(Fintype.piFinset S)

/-- The heavy case of [Li23, Lemma 4.2], with [Li23, Claim 4.3] done greedily: every set `Ŝ ⊆ S*`
on which the tampering function takes few values blockwise has a part `G` satisfying the count
bound for the extractor row, up to `(η + 8Dε')|Ŝ| + r` points. -/
theorem heavy_part {E : (Fin ℓ → B) → A → O} {s ε' η r : ℝ} (hE : ExtHyp E s ε') (hε' : 0 ≤ ε') (hη : 0 < η)
    (hr : 0 < r) (hs : s * (Fintype.card B : ℝ) ^ (ℓ - 1) ≤ r) {α α' : A} (hαα' : α ≠ α')
    (f : (Fin ℓ → B) → (Fin ℓ → B)) (W : Fin ℓ → B → Finset B) {w : ℕ} (hw : 0 < w)
    (Sstar : Finset (Fin ℓ → B))
    (hW : ∀ x ∈ Sstar, ∀ i, f x i ∈ W i (x i) ∧ #(W i (x i)) ≤ w) :
    ∀ Sh ⊆ Sstar, ∃ G ⊆ Sh,
      CntBound G (fun x => (E x α, E (f x) α'))
        (4 * ((Fintype.card B : ℝ) ^ ℓ * (w : ℝ) ^ ℓ / r) / (η * Fintype.card O)) ∧
      (#Sh : ℝ) - #G ≤
        (η + 8 * ((Fintype.card B : ℝ) ^ ℓ * (w : ℝ) ^ ℓ / r) * ε') * #Sh + r := by
  classical
  set b : ℝ := (Fintype.card B : ℝ) with hb_def
  set D : ℝ := b ^ ℓ * (w : ℝ) ^ ℓ / r
  have hb : (0 : ℝ) < b := by rw [hb_def]; exact_mod_cast Fintype.card_pos
  have hD : 0 < D := by positivity
  suffices h : ∀ n : ℕ, ∀ Sh ⊆ Sstar, #Sh ≤ n → ∃ G ⊆ Sh,
      CntBound G (fun x => (E x α, E (f x) α')) (4 * D / (η * Fintype.card O)) ∧
      (#Sh : ℝ) - #G ≤ (η + 8 * D * ε') * #Sh + r from fun Sh hSh => h _ Sh hSh le_rfl
  intro n
  induction n with
  | zero =>
    intro Sh _ hn
    rw [Nat.le_zero, card_eq_zero] at hn; subst hn
    exact ⟨∅, empty_subset _, cntBound_empty _ _, by simp; linarith⟩
  | succ n ih =>
    intro Sh hSh hn
    by_cases hsmall : (#Sh : ℝ) ≤ r
    · refine ⟨∅, empty_subset _, cntBound_empty _ _, ?_⟩
      have : 0 ≤ (η + 8 * D * ε') * #Sh := by positivity
      simp only [card_empty, Nat.cast_zero, sub_zero]; linarith
    push_neg at hsmall
    -- the averaging step of Claim 4.3
    obtain ⟨g, hg⟩ := exists_blockwise Sh f W (fun x hx i => hW x (hSh hx) i)
    set V := Sh.filter fun x => ∀ i, g i (x i) = f x i
    have hV0 : (0 : ℝ) < #V := by
      by_contra h; push_neg at h
      have : (#V : ℝ) = 0 := le_antisymm h (Nat.cast_nonneg _)
      rw [this, mul_zero] at hg; linarith
    -- the sources `Y_i`, uniform on the projections of `Ŝ`
    set Sp : Fin ℓ → Finset B := fun i => Sh.image fun x => x i
    set U := Fintype.piFinset Sp
    have hShU : Sh ⊆ U := fun x hx => Fintype.mem_piFinset.2 fun i => mem_image_of_mem _ hx
    have hVU : V ⊆ U := (filter_subset _ _).trans hShU
    have hUb : (#U : ℝ) ≤ b ^ ℓ := by
      have : #U ≤ Fintype.card (Fin ℓ → B) := card_le_univ _
      rw [Fintype.card_fun, Fintype.card_fin] at this
      rw [hb_def]; exact_mod_cast this
    have hsize : ∀ i, s ≤ #(Sp i) := by
      intro i
      have h1 : #U ≤ #(Sp i) * Fintype.card B ^ (ℓ - 1) := by
        rw [Fintype.card_piFinset, ← mul_prod_erase _ _ (mem_univ i)]
        refine Nat.mul_le_mul_left _ ?_
        have := Finset.prod_le_pow_card (univ.erase i) (fun j => #(Sp j)) (Fintype.card B)
          (fun j _ => card_le_univ _)
        rwa [card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin] at this
      have h2 : (#U : ℝ) ≤ #(Sp i) * b ^ (ℓ - 1) := by rw [hb_def]; exact_mod_cast h1
      have h3 : (#Sh : ℝ) ≤ #U := by exact_mod_cast card_le_card hShU
      have hbp : 0 < b ^ (ℓ - 1) := by positivity
      by_contra hlt; push_neg at hlt
      have : (#(Sp i) : ℝ) * b ^ (ℓ - 1) < s * b ^ (ℓ - 1) := mul_lt_mul_of_pos_right hlt hbp
      linarith
    have hext := hE Sp hsize g α α' hαα'
    have hUV : (#U : ℝ) ≤ D * #V := by
      have h1 : b ^ ℓ * #Sh ≤ b ^ ℓ * ((w : ℝ) ^ ℓ * #V) :=
        mul_le_mul_of_nonneg_left hg (by positivity)
      have h2 : D * #V = b ^ ℓ * ((w : ℝ) ^ ℓ * #V) / r := by simp only [D]; ring
      rw [h2, le_div_iff₀ hr]
      have : b ^ ℓ * r ≤ b ^ ℓ * #Sh := mul_le_mul_of_nonneg_left hsmall.le (by positivity)
      nlinarith
    obtain ⟨GV, hGV, hGVc, hGVm⟩ := piece_lemma U V hVU
      (fun y => (E y α, E (fun i => g i (y i)) α')) hη hD hUV hext
    have hGVc' : CntBound GV (fun x => (E x α, E (f x) α')) (4 * D / (η * Fintype.card O)) := by
      refine cntBound_congr hGVc fun y hy => ?_
      have := (mem_filter.1 (hGV hy)).2
      simp only [Prod.mk.injEq, true_and]
      congr 1; funext i; exact (this i).symm
    -- the rest, by induction
    have hcard : #(Sh \ V) ≤ n := by
      have h1 : #(Sh \ V) + #V = #Sh := card_sdiff_add_card_eq_card (filter_subset _ Sh)
      have h2 : 0 < #V := by exact_mod_cast hV0
      omega
    obtain ⟨GR, hGR, hGRc, hGRm⟩ := ih (Sh \ V) (sdiff_subset.trans hSh) hcard
    have hdisj : Disjoint GV GR :=
      disjoint_of_subset_left hGV (disjoint_of_subset_right hGR disjoint_sdiff)
    refine ⟨GV ∪ GR, union_subset (hGV.trans (filter_subset _ _)) (hGR.trans sdiff_subset),
      cntBound_union hdisj hGVc' hGRc, ?_⟩
    have h1 : (#(Sh \ V) : ℝ) + #V = #Sh := by
      exact_mod_cast card_sdiff_add_card_eq_card (filter_subset _ Sh)
    rw [card_union_of_disjoint hdisj, Nat.cast_add]
    nlinarith

/-- The condenser `cond(x, α) = (x_1, …, x_ℓ, emb(E(x, α)))` (Algorithm 2 of [Li23]). -/
def cond (E : (Fin ℓ → B) → A → O) (emb : O → B) (x : Fin ℓ → B) (α : A) : Fin (ℓ + 1) → B :=
  Fin.snoc (α := fun _ => B) x (emb (E x α))

/-- Heavy cells: if every cell `(y, y')` of `W` has at least `c > 0` points of `S` (counted by
`x ↦ (x_i, f(x)_i)`), there are at most `|S|/c` of them. -/
lemma card_heavy_le (S : Finset (Fin ℓ → B)) (f : (Fin ℓ → B) → (Fin ℓ → B)) (i : Fin ℓ) {c : ℝ}
    (hc : 0 < c) :
    (∑ y, (#(univ.filter fun y' => c ≤ #(S.filter fun x => x i = y ∧ f x i = y')) : ℝ)) * c ≤
      #S := by
  classical
  have h1 : (#S : ℝ) = ∑ y, ∑ y', (#(S.filter fun x => x i = y ∧ f x i = y') : ℝ) := by
    rw [card_eq_sum_card_fiberwise (f := fun x => (x i, f x i)) (t := univ)
      (fun _ _ => mem_univ _), Nat.cast_sum, Fintype.sum_prod_type]
    exact sum_congr rfl fun y _ => sum_congr rfl fun y' _ => by
      congr 2
  rw [h1, sum_mul]
  refine sum_le_sum fun y _ => ?_
  rw [card_filter, Nat.cast_sum, sum_mul]
  refine sum_le_sum fun y' _ => ?_
  split_ifs with h
  · simpa using h
  · simp

/-- The points with a block `x_i` in a set `V_i` of at most `v` values: at most `ℓ v b^{ℓ-1}`. -/
lemma card_bad_le (V : Fin ℓ → Finset B) {v : ℝ} (hv : ∀ i, (#(V i) : ℝ) ≤ v) :
    (#(univ.filter fun x : Fin ℓ → B => ∃ i, x i ∈ V i) : ℝ) ≤
      ℓ * v * (Fintype.card B : ℝ) ^ (ℓ - 1) := by
  classical
  have h1 : univ.filter (fun x : Fin ℓ → B => ∃ i, x i ∈ V i) ⊆
      univ.biUnion fun i => Fintype.piFinset (Function.update (fun _ => univ) i (V i)) := by
    intro x hx
    obtain ⟨i, hi⟩ := (mem_filter.1 hx).2
    refine mem_biUnion.2 ⟨i, mem_univ _, Fintype.mem_piFinset.2 fun j => ?_⟩
    by_cases hj : j = i
    · subst hj; simpa using hi
    · simp [Function.update_of_ne hj]
  have h2 := (card_le_card h1).trans card_biUnion_le
  have h3 : ∀ i, #(Fintype.piFinset (Function.update (fun _ => (univ : Finset B)) i (V i))) =
      #(V i) * Fintype.card B ^ (ℓ - 1) := by
    intro i
    rw [Fintype.card_piFinset, ← mul_prod_erase _ _ (mem_univ i), Function.update_self]
    congr 1
    rw [prod_congr rfl (fun j hj => by rw [Function.update_of_ne (ne_of_mem_erase hj)]),
      prod_const, card_erase_of_mem (mem_univ _)]
    simp only [card_univ, Fintype.card_fin]
  simp_rw [h3] at h2
  calc _ ≤ ((∑ i, #(V i) * Fintype.card B ^ (ℓ - 1) : ℕ) : ℝ) := by exact_mod_cast h2
    _ ≤ ∑ i : Fin ℓ, v * (Fintype.card B : ℝ) ^ (ℓ - 1) := by
        push_cast
        exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hv i) (by positivity)
    _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- [Li23, Lemma 4.2], flat case: `X` uniform on `S` with `|S| = l`, `X' = f(X)`. Parameters: `h`
is the threshold of the heavy cells (`H_i` of [Li23] are the cells `(x_i, f(x)_i)` with at least
`h l` points), `w` the bound on the number of heavy partners of a value (the sets `V_i` of
[Li23]), `r` the size below which the greedy decomposition of Claim 4.3 stops, `η` the parameter of
Lemma 2.26 and `θ = 2^{-k'}`. -/
theorem lemma42_flat {E : (Fin ℓ → B) → A → O} {emb : O → B} (hemb : Function.Injective emb)
    {s ε' η r h θ ε : ℝ} {w : ℕ} (hE : ExtHyp E s ε') (hε' : 0 ≤ ε') (hη : 0 < η) (hr : 0 < r)
    (hs : s * (Fintype.card B : ℝ) ^ (ℓ - 1) ≤ r) (hw : 0 < w) (hh : 0 < h) (hθ : 0 < θ)
    (hθh : 4 * ((Fintype.card B : ℝ) ^ ℓ * (w : ℝ) ^ ℓ / r) / (η * Fintype.card O) ≤ θ)
    {l : ℕ+} (S : Finset (Fin ℓ → B)) (hS : #S = l)
    (hε : ℓ * (Fintype.card B * (h * l) / θ) + ℓ * (1 / (h * w)) * (Fintype.card B : ℝ) ^ (ℓ - 1) +
      ((η + 8 * ((Fintype.card B : ℝ) ^ ℓ * (w : ℝ) ^ ℓ / r) * ε') * l + r) ≤ ε * l)
    (f : (Fin ℓ → B) → (Fin ℓ → B)) (α α' : A) (hαα' : α ≠ α') :
    CondGood (cond E emb) θ ε (fun x => if x.1 ∈ S ∧ f x.1 = x.2 then 1 / (l : ℝ) else 0)
      α α' := by
  classical
  set L : ℝ := (l : ℝ) with hL_def
  have hL : 0 < L := by rw [hL_def]; exact_mod_cast l.pos
  set b : ℝ := (Fintype.card B : ℝ) with hb_def
  have hb : 0 < b := by rw [hb_def]; exact_mod_cast Fintype.card_pos
  set D : ℝ := b ^ ℓ * (w : ℝ) ^ ℓ / r
  set cnt : Fin ℓ → B → B → ℕ := fun i y y' => #(S.filter fun x => x i = y ∧ f x i = y')
  set light : Fin ℓ → (Fin ℓ → B) → Prop := fun i x => (cnt i (x i) (f x i) : ℝ) < h * L
  set T : Fin ℓ → Finset (Fin ℓ → B) := fun i => S.filter fun x => light i x ∧ ∀ j < i, ¬ light j x
  set S2 := S.filter fun x => ∀ i, ¬ light i x
  set W : Fin ℓ → B → Finset B := fun i y => univ.filter fun y' => h * L ≤ (cnt i y y' : ℝ)
  set Vb : Fin ℓ → Finset B := fun i => univ.filter fun y => w < #(W i y)
  set Sst := S2.filter fun x => ∀ i, x i ∉ Vb i
  -- the light rows ([Li23], the sets `T_i`)
  have hlc : ∀ i o o', (#((T i).filter fun x => (x i, f x i) = (o, o')) : ℝ) ≤ h * L := by
    intro i o o'
    by_cases hne : ((T i).filter fun x => (x i, f x i) = (o, o')).Nonempty
    · obtain ⟨x, hx⟩ := hne
      obtain ⟨hxT, hxe⟩ := mem_filter.1 hx
      obtain ⟨-, hxl, -⟩ := mem_filter.1 hxT
      rw [Prod.mk.injEq] at hxe
      have h1 : #((T i).filter fun x => (x i, f x i) = (o, o')) ≤ cnt i o o' := by
        refine card_le_card fun z hz => ?_
        obtain ⟨hzT, hze⟩ := mem_filter.1 hz
        rw [Prod.mk.injEq] at hze
        exact mem_filter.2 ⟨(mem_filter.1 hzT).1, hze⟩
      have h2 : (cnt i o o' : ℝ) < h * L := by simp only [light] at hxl; rwa [hxe.1, hxe.2] at hxl
      exact (Nat.cast_le.2 h1).trans h2.le
    · rw [not_nonempty_iff_eq_empty.1 hne, card_empty, Nat.cast_zero]; positivity
  choose Gl hGlsub hGlc hGlm using fun i =>
    light_part (T i) (fun x => (x i, f x i)) hθ (by positivity : 0 ≤ h * L) (hlc i)
  -- the heavy case ([Li23], the set `S*`)
  have hWst : ∀ x ∈ Sst, ∀ i, f x i ∈ W i (x i) ∧ #(W i (x i)) ≤ w := by
    intro x hx i
    obtain ⟨hx2, hxv⟩ := mem_filter.1 hx
    have hnl := (mem_filter.1 hx2).2 i
    simp only [light, not_lt] at hnl
    refine ⟨mem_filter.2 ⟨mem_univ _, hnl⟩, ?_⟩
    have := hxv i
    simp only [Vb, mem_filter, mem_univ, true_and, not_lt] at this
    exact this
  obtain ⟨GH, hGHsub, hGHc, hGHm⟩ :=
    heavy_part hE hε' hη hr hs hαα' f W hw Sst hWst Sst subset_rfl
  -- inclusions
  have hTS : ∀ i, T i ⊆ S := fun i => filter_subset _ _
  have hS2S : S2 ⊆ S := filter_subset _ _
  have hSstS2 : Sst ⊆ S2 := filter_subset _ _
  -- the parts
  set G : Fin (ℓ + 1) → Finset (Fin ℓ → B) := Fin.snoc (α := fun _ => Finset (Fin ℓ → B)) Gl GH
  have hGc : ∀ i, G (Fin.castSucc i) = Gl i := fun i => by simp [G]
  have hGl : G (Fin.last ℓ) = GH := by simp [G]
  have hdTT : ∀ a b, a ≠ b → Disjoint (T a) (T b) := by
    intro a b hab
    rw [disjoint_left]
    intro x hxa hxb
    obtain ⟨-, hla, hma⟩ := mem_filter.1 hxa
    obtain ⟨-, hlb, hmb⟩ := mem_filter.1 hxb
    rcases lt_or_gt_of_ne hab with h | h
    · exact hmb a h hla
    · exact hma b h hlb
  have hdTS : ∀ a, Disjoint (T a) S2 := by
    intro a
    rw [disjoint_left]
    intro x hxa hx2
    exact (mem_filter.1 hx2).2 a (mem_filter.1 hxa).2.1
  refine condGood_of_parts hS f α α' G (fun j => ?_) (fun i j hij => ?_) (fun j => ?_) ?_
  · refine Fin.lastCases ?_ (fun i => ?_) j
    · rw [hGl]; exact hGHsub.trans (hSstS2.trans hS2S)
    · rw [hGc]; exact (hGlsub i).trans (hTS i)
  · induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => exact absurd rfl hij
      | cast b =>
        rw [hGl, hGc]
        exact disjoint_of_subset_left (hGHsub.trans hSstS2)
          (disjoint_of_subset_right (hGlsub b) (hdTS b).symm)
    | cast a =>
      induction j using Fin.lastCases with
      | last =>
        rw [hGl, hGc]
        exact disjoint_of_subset_left (hGlsub a)
          (disjoint_of_subset_right (hGHsub.trans hSstS2) (hdTS a))
      | cast b =>
        rw [hGc, hGc]
        have hab : a ≠ b := fun h => hij (h ▸ rfl)
        exact disjoint_of_subset_left (hGlsub a) (disjoint_of_subset_right (hGlsub b) (hdTT a b hab))
  · induction j using Fin.lastCases with
    | last =>
      rw [hGl]
      refine cntBound_map hθ.le (cntBound_mono hGHc hθh) emb hemb fun y _ => ?_
      simp [cond]
    | cast i =>
      rw [hGc]
      refine cntBound_congr (hGlc i) fun y _ => ?_
      simp [cond]
  · have hSL : (#S : ℝ) = L := by rw [hS]
    have hsumG : ∑ j, (#(G j) : ℝ) = ∑ i, (#(Gl i) : ℝ) + #GH := by
      rw [Fin.sum_univ_castSucc]; simp only [hGc, hGl]
    -- the parts `T_i` and `S''` cover `S`
    have hcov : S ⊆ (univ.biUnion T) ∪ S2 := by
      intro x hx
      by_cases hex : ∃ i, light i x
      · have hne : (univ.filter fun i => light i x).Nonempty := by
          obtain ⟨i, hi⟩ := hex; exact ⟨i, mem_filter.2 ⟨mem_univ _, hi⟩⟩
        have hi : light ((univ.filter fun i => light i x).min' hne) x :=
          (mem_filter.1 (min'_mem _ hne)).2
        refine mem_union_left _ (mem_biUnion.2 ⟨_, mem_univ _, mem_filter.2 ⟨hx, hi,
          fun j hj hlj => ?_⟩⟩)
        exact absurd hj (not_lt.2 (min'_le _ j (mem_filter.2 ⟨mem_univ _, hlj⟩)))
      · push_neg at hex; exact mem_union_right _ (mem_filter.2 ⟨hx, hex⟩)
    have hcover : (#S : ℝ) ≤ ∑ i, (#(T i) : ℝ) + #S2 := by
      have := (card_le_card hcov).trans ((card_union_le _ _).trans
        (Nat.add_le_add_right card_biUnion_le _))
      exact_mod_cast this
    -- the sets `V_i` are small
    have hVb : ∀ i, (#(Vb i) : ℝ) ≤ 1 / (h * w) := by
      intro i
      have h1 := card_heavy_le S f i (by positivity : 0 < h * L)
      have h2 : (#(Vb i) : ℝ) * w ≤ ∑ y, (#(W i y) : ℝ) := by
        calc (#(Vb i) : ℝ) * w = ∑ y ∈ Vb i, (w : ℝ) := by rw [sum_const, nsmul_eq_mul]
          _ ≤ ∑ y ∈ Vb i, (#(W i y) : ℝ) := sum_le_sum fun y hy => by
              have := (mem_filter.1 hy).2; exact_mod_cast this.le
          _ ≤ ∑ y, (#(W i y) : ℝ) :=
              sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.cast_nonneg _
      have h3 : (∑ y, (#(W i y) : ℝ)) * (h * L) ≤ L := h1.trans hSL.le
      have h4 : (#(Vb i) : ℝ) * w * (h * L) ≤ L :=
        (mul_le_mul_of_nonneg_right h2 (by positivity)).trans h3
      rw [le_div_iff₀ (by positivity)]
      by_contra hc; push_neg at hc
      nlinarith [mul_lt_mul_of_pos_right hc hL]
    have hbad : (#S2 : ℝ) - #Sst ≤ ℓ * (1 / (h * w)) * b ^ (ℓ - 1) := by
      have h1 : S2 \ Sst ⊆ univ.filter fun x : Fin ℓ → B => ∃ i, x i ∈ Vb i := by
        intro x hx
        obtain ⟨hx2, hxs⟩ := mem_sdiff.1 hx
        refine mem_filter.2 ⟨mem_univ _, ?_⟩
        by_contra hc; push_neg at hc
        exact hxs (mem_filter.2 ⟨hx2, hc⟩)
      have h2 : (#(S2 \ Sst) : ℝ) + #Sst = #S2 := by
        exact_mod_cast card_sdiff_add_card_eq_card hSstS2
      have h3 := (Nat.cast_le (α := ℝ)).2 (card_le_card h1)
      have h4 := card_bad_le Vb hVb
      linarith
    have hlight : ∑ i, ((#(T i) : ℝ) - #(Gl i)) ≤ ℓ * (b * (h * L) / θ) := by
      calc _ ≤ ∑ i : Fin ℓ, b * (h * L) / θ := sum_le_sum fun i _ => hGlm i
        _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hheavy : (#Sst : ℝ) - #GH ≤ (η + 8 * D * ε') * L + r := by
      have h1 : (#Sst : ℝ) ≤ L := by
        rw [← hSL]; exact_mod_cast card_le_card (hSstS2.trans hS2S)
      have h2 : 0 ≤ η + 8 * D * ε' := by positivity
      nlinarith [hGHm]
    rw [hsumG, hSL]
    rw [sum_sub_distrib] at hlight
    linarith

/-- [Li23, Lemma 4.2] with explicit parameters: `cond E emb` is a `(k, log(1/θ), ε)`
non-malleable somewhere condenser with advice, for any `l ≤ 2^k` that makes the error of the flat
case at most `ε`. -/
theorem lemma42 {E : (Fin ℓ → B) → A → O} {emb : O → B} (hemb : Function.Injective emb)
    {s ε' η r h θ ε k : ℝ} {w : ℕ} (hE : ExtHyp E s ε') (hε' : 0 ≤ ε') (hη : 0 < η) (hr : 0 < r)
    (hs : s * (Fintype.card B : ℝ) ^ (ℓ - 1) ≤ r) (hw : 0 < w) (hh : 0 < h) (hθ : 0 < θ)
    (hθh : 4 * ((Fintype.card B : ℝ) ^ ℓ * (w : ℝ) ^ ℓ / r) / (η * Fintype.card O) ≤ θ)
    (l : ℕ+) (hl : (l : ℝ) ≤ (2 : ℝ) ^ k)
    (hε : ℓ * (Fintype.card B * (h * l) / θ) + ℓ * (1 / (h * w)) * (Fintype.card B : ℝ) ^ (ℓ - 1) +
      ((η + 8 * ((Fintype.card B : ℝ) ^ ℓ * (w : ℝ) ^ ℓ / r) * ε') * l + r) ≤ ε * l) :
    IsNMSCond (cond E emb) k θ ε :=
  isNMSCond_of_flat l hl fun S hS f α α' hαα' =>
    lemma42_flat hemb hE hε' hη hr hs hw hh hθ hθh S hS hε f α α' hαα'

end Lemma42

end AdvCB
