/-
# The lifting lemma (Lemma 3.4; proof in Appendix B.1)

The proof is that of the paper. For a deterministic adversary `A` with at most `j` queries and a
set `Y ⊆ Γ` of codewords, `delta` is `δ(A, Y) = SD((View_A(C), M); (View_A(C), U))`, where `C` is
uniform on `Y`, `M = Dec(C)`, and `U` is uniform on `ℳ` and independent of `C`. Claim (6) of the
paper is `delta_view_le`, and the step for one surviving cell, (7), is `one_cell`.
-/
import CnmcLean.Skeleton.Knowledge
import CnmcLean.Section2Proofs

open Finset Paper

namespace Cnmc

variable {t : ℕ} {Q M : Type} [Fintype Q] [DecidableEq Q] [Fintype M] [DecidableEq M]

/-! ### The function `g` -/

lemma gpot_nonneg {τ α x : ℝ} (hτ : 0 < τ) (hx : 0 ≤ x) : 0 ≤ gpot τ α x :=
  le_min hx (mul_nonneg (Real.rpow_nonneg hτ.le _) (Real.rpow_nonneg hx _))

lemma gpot_zero {τ α : ℝ} (hα : 0 < α) : gpot τ α 0 = 0 := by
  simp [gpot, Real.zero_rpow hα.ne']

lemma gpot_of_le {τ α x : ℝ} (hτ : 0 < τ) (hα : 0 < α) (hα1 : α < 1) (hx : 0 ≤ x)
    (hxτ : x ≤ τ) : gpot τ α x = x := by
  unfold gpot
  refine min_eq_left ?_
  rcases hx.eq_or_lt with rfl | hx'
  · rw [Real.zero_rpow hα.ne', mul_zero]
  · calc x = x ^ (1 - α) * x ^ α := by
          rw [← Real.rpow_add hx', sub_add_cancel, Real.rpow_one]
      _ ≤ τ ^ (1 - α) * x ^ α := by gcongr

lemma gpot_of_ge {τ α x : ℝ} (hτ : 0 < τ) (hα1 : α < 1) (hxτ : τ ≤ x) :
    gpot τ α x = τ ^ (1 - α) * x ^ α := by
  unfold gpot
  refine min_eq_right ?_
  have hx' : 0 < x := hτ.trans_le hxτ
  calc τ ^ (1 - α) * x ^ α ≤ x ^ (1 - α) * x ^ α := by gcongr
    _ = x := by rw [← Real.rpow_add hx', sub_add_cancel, Real.rpow_one]

/-- `g(x) = x (τ/x)^{1-α}` for `x ≥ τ`. -/
lemma gpot_eq_mul {τ α x : ℝ} (hτ : 0 < τ) (hα1 : α < 1) (hxτ : τ ≤ x) :
    gpot τ α x = x * (τ / x) ^ (1 - α) := by
  have hx : 0 < x := hτ.trans_le hxτ
  rw [gpot_of_ge hτ hα1 hxτ, Real.div_rpow hτ.le hx.le]
  have : x ^ α * x ^ (1 - α) = x := by rw [← Real.rpow_add hx]; simp
  have h0 : x ^ (1 - α) ≠ 0 := (Real.rpow_pos_of_pos hx _).ne'
  field_simp
  linarith

namespace Decoder

variable (C : Decoder t Q M)

/-! ### Weights -/

lemma wt_nonneg (X : Finset (Word t Q)) : 0 ≤ C.wt X := by unfold wt; positivity

lemma wt_mono {X Y : Finset (Word t Q)} (h : X ⊆ Y) : C.wt X ≤ C.wt Y := by
  unfold wt
  gcongr

lemma valid_inter_nonempty {X : Finset (Word t Q)} (h : 0 < C.wt X) : (C.valid ∩ X).Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  intro he
  simp [wt, he] at h

lemma wt_eq_zero {X : Finset (Word t Q)} (h : ¬ (C.valid ∩ X).Nonempty) : C.wt X = 0 := by
  rw [Finset.not_nonempty_iff_eq_empty] at h
  simp [wt, h]

/-! ### The distance `δ(A, Y)` -/

variable [Nonempty M] {β : Type}

/-- The uniform distribution on the messages. -/
noncomputable def unifM : PMF M := unif univ univ_nonempty

/-- The pair `(F(c), Dec(c))`. -/
noncomputable def pairM (F : Word t Q → β) (c : Word t Q) : PMF (β × Option M) :=
  PMF.pure (F c, C.dec c)

omit [Fintype Q] [DecidableEq Q] [DecidableEq M] in
/-- The pair `(F(c), U)` for a uniform message `U`. -/
noncomputable def pairU (F : Word t Q → β) (c : Word t Q) : PMF (β × Option M) :=
  (unifM (M := M)).map fun m => (F c, some m)

/-- `δ(F, Y) = SD((F(C), Dec(C)); (F(C), U))`, for `C` uniform on `Y`. -/
noncomputable def delta (F : Word t Q → β) (Y : Finset (Word t Q)) (h : Y.Nonempty) : ℝ :=
  SD ((unif Y h).bind (C.pairM F)) ((unif Y h).bind (pairU F))

lemma delta_le_one (F : Word t Q → β) (Y : Finset (Word t Q)) (h : Y.Nonempty) :
    C.delta F Y h ≤ 1 := SD_le_one _ _

omit [Nonempty M] [DecidableEq Q] [Fintype M] in
lemma unif_map_dec_toReal (Y : Finset (Word t Q)) (h : Y.Nonempty) (m : M) :
    (((unif Y h).map C.dec) (some m)).toReal = (C.labCount Y m : ℝ) / Y.card := by
  classical
  change (((unif Y h).bind (fun c => PMF.pure (C.dec c))) (some m)).toReal = _
  rw [unif_bind_toReal, inv_mul_eq_div]
  congr 1
  unfold labCount
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [PMF.pure_apply]
  by_cases hc : C.dec c = some m
  · simp [hc]
  · simp [hc, Ne.symm hc]

omit [DecidableEq M] in
lemma unifM_map_some_toReal (m : M) :
    (((unifM (M := M)).map some) (some m)).toReal = 1 / (Fintype.card M : ℝ) := by
  classical
  change (((unif univ univ_nonempty).bind (fun c : M => PMF.pure (some c))) (some m)).toReal = _
  rw [unif_bind_toReal, Finset.card_univ, Finset.sum_eq_single m]
  · simp
  · intro b _ hb
    rw [PMF.pure_apply]
    simp [Ne.symm hb]
  · simp

/-- `empSD Y` is `SD(M|_{C ∈ Y}; U)`, that is `SD(M; U)` for `C` uniform on `Y ⊆ Γ` and
`M = Dec(C)`. -/
lemma empSD_eq_SD {Y : Finset (Word t Q)} (h : Y.Nonempty) (hY : Y ⊆ C.valid) :
    C.empSD Y = SD ((unif Y h).map C.dec) ((unifM (M := M)).map some) := by
  classical
  unfold SD empSD
  rw [tsum_fintype, Fintype.sum_option]
  have h1 : (((unif Y h).map C.dec) none) = 0 := by
    rw [PMF.apply_eq_zero_iff, PMF.support_map]
    rintro ⟨c, hc, hn⟩
    have hc' : c ∈ Y := by
      by_contra h0
      exact hc (by simp [unif_apply, h0])
    exact (C.notMem_valid.2 hn) (hY hc')
  have h2 : (((unifM (M := M)).map some) none) = 0 := by
    rw [PMF.apply_eq_zero_iff, PMF.support_map]
    rintro ⟨c, -, hn⟩
    cases hn
  rw [h1, h2]
  simp only [sub_self, abs_zero, zero_add, unif_map_dec_toReal, unifM_map_some_toReal]

/-- If `F` is constant on `Y`, then `δ(F, Y) ≤ SD(M|_{C ∈ Y}; U)`. -/
lemma delta_const {F : Word t Q → β} {Y : Finset (Word t Q)} (h : Y.Nonempty)
    (hY : Y ⊆ C.valid) (b : β) (hF : ∀ c ∈ Y, F c = b) : C.delta F Y h ≤ C.empSD Y := by
  classical
  have e1 : (unif Y h).bind (C.pairM F) = ((unif Y h).map C.dec).map (fun o => (b, o)) := by
    rw [PMF.map_comp]
    change _ = (unif Y h).bind _
    ext x
    rw [PMF.bind_apply, PMF.bind_apply]
    refine tsum_congr fun c => ?_
    by_cases hc : c ∈ Y
    · simp [pairM, hF c hc]
    · simp [unif_apply, hc]
  have e2 : (unif Y h).bind (pairU F) = ((unifM (M := M)).map some).map (fun o => (b, o)) := by
    rw [PMF.map_comp]
    have : (unif Y h).bind (pairU (M := M) F) =
        (unif Y h).bind (fun _ => (unifM (M := M)).map ((fun o => (b, o)) ∘ some)) := by
      ext x
      rw [PMF.bind_apply, PMF.bind_apply]
      refine tsum_congr fun c => ?_
      by_cases hc : c ∈ Y
      · simp [pairU, hF c hc, Function.comp_def]
      · simp [unif_apply, hc]
    rw [this, PMF.bind_const]
  unfold delta
  rw [e1, e2, C.empSD_eq_SD h hY]
  exact SD_map_le _ _ _

/-- If `F = φ ∘ F'` on `Y`, then `δ(F, Y) ≤ δ(F', Y)`. -/
lemma delta_comp_le {β' : Type} {F : Word t Q → β} {F' : Word t Q → β'} (φ : β' → β)
    {Y : Finset (Word t Q)} (h : Y.Nonempty) (hF : ∀ c ∈ Y, F c = φ (F' c)) :
    C.delta F Y h ≤ C.delta F' Y h := by
  classical
  have e1 : (unif Y h).bind (C.pairM F) =
      ((unif Y h).bind (C.pairM F')).map (Prod.map φ id) := by
    rw [PMF.map_bind]
    ext x
    rw [PMF.bind_apply, PMF.bind_apply]
    refine tsum_congr fun c => ?_
    by_cases hc : c ∈ Y
    · simp [pairM, hF c hc, PMF.pure_map]
    · simp [unif_apply, hc]
  have e2 : (unif Y h).bind (pairU (M := M) F) =
      ((unif Y h).bind (pairU F')).map (Prod.map φ id) := by
    rw [PMF.map_bind]
    ext x
    rw [PMF.bind_apply, PMF.bind_apply]
    refine tsum_congr fun c => ?_
    by_cases hc : c ∈ Y
    · simp [pairU, hF c hc, PMF.map_comp, Function.comp_def]
    · simp [unif_apply, hc]
  unfold delta
  rw [e1, e2]
  exact SD_map_le _ _ _

/-- If we replace `Y'` by a larger set `Y`, then `δ` changes by at most `2 |Y ∖ Y'|/|Y|`: each of the
two pairs is the image of `C` under one and the same randomised map. -/
lemma delta_subset_le (F : Word t Q → β) {Y Y' : Finset (Word t Q)} (h : Y.Nonempty)
    (h' : Y'.Nonempty) (hs : Y' ⊆ Y) :
    C.delta F Y' h' ≤ C.delta F Y h + 2 * (((Y \ Y').card : ℝ) / Y.card) := by
  classical
  have h0 : SD (unif Y' h') (unif Y h) ≤ ((Y \ Y').card : ℝ) / Y.card := by
    convert SD_unif_subset h h' hs
  have h1 := (SD_bind_left_le (unif Y' h') (unif Y h) (C.pairM F)).trans h0
  have h2 := (SD_bind_left_le (unif Y' h') (unif Y h) (pairU (M := M) F)).trans h0
  have h3 := SD_triangle ((unif Y' h').bind (C.pairM F)) ((unif Y h).bind (C.pairM F))
    ((unif Y' h').bind (pairU F))
  have h4 := SD_triangle ((unif Y h).bind (C.pairM F)) ((unif Y h).bind (pairU F))
    ((unif Y' h').bind (pairU F))
  rw [SD_comm] at h2
  unfold delta
  linarith

/-! ### The answers of the super-strong oracle (Lemma 3.3(a)) -/

section Oracle

variable (μ₀ μ₁ : M)

omit [Fintype Q] [Fintype M] [Nonempty M] [DecidableEq Q] [DecidableEq M] in
/-- The view of an algorithm that interacts with the oracle that holds `γ`. -/
noncomputable def sview {Out : Type} {q : ℕ}
    (a : Algorithm (Tampering fun _ : Fin t => Q) (Answer (fun _ : Fin t => Q) M) Out q)
    (γ : Word t Q) : List (Answer (fun _ : Fin t => Q) M) :=
  a.view (oracle .superStrong C.dec μ₀ μ₁ γ) .alive

/-- The first answer. -/
noncomputable def ans (f : Tamper t Q) (γ : Word t Q) : Answer (fun _ : Fin t => Q) M :=
  (oracle .superStrong C.dec μ₀ μ₁ γ .alive f).1

omit [Fintype M] [Nonempty M] [DecidableEq M] in
/-- The oracle: `same` if `f(γ) = γ`, `⊥` (and dead) if `f(γ) ∉ Γ`, and `f(γ)` otherwise. -/
lemma oracle_cases (f : Tamper t Q) (γ : Word t Q) :
    (f.apply γ = γ ∧ oracle .superStrong C.dec μ₀ μ₁ γ .alive f = (.same, .alive)) ∨
    (f.apply γ ≠ γ ∧ f.apply γ ∉ C.valid ∧
      oracle .superStrong C.dec μ₀ μ₁ γ .alive f = (.bot, .dead)) ∨
    (f.apply γ ≠ γ ∧ f.apply γ ∈ C.valid ∧
      oracle .superStrong C.dec μ₀ μ₁ γ .alive f = (.codeword (f.apply γ), .alive)) := by
  have ha : Tampering.apply (Sg := fun _ : Fin t => Q) f γ = f.apply γ := rfl
  by_cases h1 : f.apply γ = γ
  · left; exact ⟨h1, by simp [oracle, ha, h1]⟩
  right
  rcases hd : C.dec (f.apply γ) with _ | m
  · left; exact ⟨h1, C.notMem_valid.2 hd, by simp [oracle, ha, h1, hd]⟩
  · right; exact ⟨h1, C.mem_valid.2 ⟨m, hd⟩, by simp [oracle, ha, h1, hd, lastStep]⟩

omit [Fintype M] [Nonempty M] [DecidableEq M] in
/-- Lemma 3.3(a), answer `same`. -/
lemma ans_same_iff (B : Fin t → Finset Q) (f : Tamper t Q) {γ : Word t Q} (hγ : γ ∈ box B) :
    C.ans μ₀ μ₁ f γ = .same ↔ γ ∈ cbSame B f := by
  rw [mem_cbSame, ans]
  rcases C.oracle_cases μ₀ μ₁ f γ with ⟨h, e⟩ | ⟨h, -, e⟩ | ⟨h, -, e⟩ <;> simp [e, h, hγ]

omit [Fintype M] [Nonempty M] [DecidableEq M] in
/-- Lemma 3.3(a), answer `⊥`. -/
lemma ans_bot_iff (S : Finset (Word t Q)) (f : Tamper t Q) {γ : Word t Q} (hγ : γ ∈ S) :
    C.ans μ₀ μ₁ f γ = .bot ↔ γ ∈ C.cellBot S f := by
  rw [cellBot, Finset.mem_filter, ans]
  rcases C.oracle_cases μ₀ μ₁ f γ with ⟨h, e⟩ | ⟨h, h', e⟩ | ⟨h, h', e⟩
  · simp [e, h]
  · simp [e, h, hγ, h']
  · simp [e, h']

omit [Fintype M] [Nonempty M] [DecidableEq M] in
/-- Lemma 3.3(a), answer `γ̃ ∈ Γ`. -/
lemma ans_word_iff (B : Fin t → Finset Q) (f : Tamper t Q) {γ w : Word t Q} (hγ : γ ∈ box B)
    (hw : w ∈ C.valid) :
    C.ans μ₀ μ₁ f γ = .codeword w ↔ γ ∈ (cbTo B f w).erase w := by
  rw [Finset.mem_erase, mem_cbTo, ans]
  rcases C.oracle_cases μ₀ μ₁ f γ with ⟨h, e⟩ | ⟨h, h', e⟩ | ⟨h, h', e⟩
  · rw [e, h]
    simp only [reduceCtorEq, false_iff, not_and]
    exact fun h1 _ h2 => h1 h2
  · rw [e]
    simp only [reduceCtorEq, false_iff, not_and]
    exact fun _ _ h2 => h' (h2 ▸ hw)
  · rw [e]
    simp only [Answer.codeword.injEq, hγ, true_and]
    exact ⟨fun h1 => ⟨fun h2 => h (h1.trans h2.symm), h1⟩, fun h1 => h1.2⟩

omit [Fintype M] [Nonempty M] [DecidableEq M] in
lemma ans_mem (f : Tamper t Q) (γ : Word t Q) :
    C.ans μ₀ μ₁ f γ = .bot ∨ C.ans μ₀ μ₁ f γ = .same ∨
      ∃ w ∈ C.valid, C.ans μ₀ μ₁ f γ = .codeword w := by
  unfold ans
  rcases C.oracle_cases μ₀ μ₁ f γ with ⟨h, e⟩ | ⟨h, h', e⟩ | ⟨h, h', e⟩
  · simp [e]
  · simp [e]
  · simp [e, h']

omit [Fintype Q] [Fintype M] [Nonempty M] [DecidableEq Q] [DecidableEq M] in
/-- After self-destruct the view does not depend on the codeword. -/
lemma view_dead {Out : Type} {q : ℕ}
    (a : Algorithm (Tampering fun _ : Fin t => Q) (Answer (fun _ : Fin t => Q) M) Out q)
    (γ γ' : Word t Q) :
    a.view (oracle .superStrong C.dec μ₀ μ₁ γ) .dead =
      a.view (oracle .superStrong C.dec μ₀ μ₁ γ') .dead := by
  induction a with
  | output o => rfl
  | query f next ih => exact congrArg (_ :: ·) (ih _)

omit [Fintype M] [Nonempty M] [DecidableEq M] in
lemma sview_query_alive {Out : Type} {q : ℕ} (f : Tamper t Q)
    (next : Answer (fun _ : Fin t => Q) M →
      Algorithm (Tampering fun _ : Fin t => Q) (Answer (fun _ : Fin t => Q) M) Out q)
    (γ : Word t Q) (h : C.ans μ₀ μ₁ f γ ≠ .bot) :
    C.sview μ₀ μ₁ (.query f next) γ =
      C.ans μ₀ μ₁ f γ :: C.sview μ₀ μ₁ (next (C.ans μ₀ μ₁ f γ)) γ := by
  unfold ans at h
  unfold sview ans
  rw [Algorithm.view]
  rcases C.oracle_cases μ₀ μ₁ f γ with ⟨-, e⟩ | ⟨-, -, e⟩ | ⟨-, -, e⟩
  · rw [e]
  · rw [e] at h; exact absurd rfl h
  · rw [e]

omit [Fintype M] [Nonempty M] [DecidableEq M] in
lemma sview_query_dead {Out : Type} {q : ℕ} (f : Tamper t Q)
    (next : Answer (fun _ : Fin t => Q) M →
      Algorithm (Tampering fun _ : Fin t => Q) (Answer (fun _ : Fin t => Q) M) Out q)
    (γ γ' : Word t Q) (h : C.ans μ₀ μ₁ f γ = .bot) (h' : C.ans μ₀ μ₁ f γ' = .bot) :
    C.sview μ₀ μ₁ (.query f next) γ = C.sview μ₀ μ₁ (.query f next) γ' := by
  have key : ∀ γ, C.ans μ₀ μ₁ f γ = .bot →
      oracle .superStrong C.dec μ₀ μ₁ γ .alive f = (.bot, .dead) := by
    intro γ h
    unfold ans at h
    rcases C.oracle_cases μ₀ μ₁ f γ with ⟨-, e⟩ | ⟨-, -, e⟩ | ⟨-, -, e⟩
    · rw [e] at h; cases h
    · exact e
    · rw [e] at h; cases h
  unfold sview
  rw [Algorithm.view, Algorithm.view, key γ h, key γ' h']
  exact congrArg (_ :: ·) (C.view_dead μ₀ μ₁ _ _ _)

end Oracle

/-! ### The induction -/

/-- (7), one surviving cell. Let `Y ⊆ Y⁺` be the sets of the codewords in the cell and in its box,
so that `|Y⁺ ∖ Y| ≤ 1`. The bound for the box gives the bound for the cell. -/
lemma one_cell {τ α c₀ : ℝ} (hτ : 0 < τ) (hα : 0 < α) (hα1 : α < 1) (hc₀ : 0 ≤ c₀)
    (F : Word t Q → β) {P P' : Finset (Word t Q)} (hPP : P ⊆ P')
    (h1 : ((C.valid ∩ P') \ (C.valid ∩ P)).card ≤ 1)
    (h : (C.valid ∩ P).Nonempty) (h' : (C.valid ∩ P').Nonempty)
    (hind : C.delta F _ h' ≤ min 1 ((τ / C.wt P') ^ (1 - α)) + c₀) :
    C.wt P * C.delta F _ h ≤
      gpot τ α (C.wt P) + C.wt P * (c₀ + 2 / (τ * C.valid.card)) := by
  have hV : (0 : ℝ) < C.valid.card := by
    obtain ⟨c, hc⟩ := h
    exact_mod_cast Finset.card_pos.2 ⟨c, (Finset.mem_inter.1 hc).1⟩
  have hw : 0 < C.wt P := div_pos (by exact_mod_cast h.card_pos) hV
  have h2 : 0 ≤ 2 / (τ * C.valid.card) := by positivity
  by_cases hlow : C.wt P < τ
  · rw [gpot_of_le hτ hα hα1 hw.le hlow.le]
    have := C.delta_le_one F _ h
    nlinarith [mul_nonneg hw.le (add_nonneg hc₀ h2)]
  push Not at hlow
  have hPP' : C.wt P ≤ C.wt P' := C.wt_mono hPP
  have hsub : C.valid ∩ P ⊆ C.valid ∩ P' := Finset.inter_subset_inter_left hPP
  -- replace the cell by its box
  have hcard : τ * C.valid.card ≤ (C.valid ∩ P').card := by
    have := hlow.trans hPP'
    unfold wt at this
    rwa [le_div_iff₀ hV] at this
  have hd : (((C.valid ∩ P') \ (C.valid ∩ P)).card : ℝ) / (C.valid ∩ P').card ≤
      1 / (τ * C.valid.card) := by
    have : (((C.valid ∩ P') \ (C.valid ∩ P)).card : ℝ) ≤ 1 := by exact_mod_cast h1
    gcongr
  have hstep := C.delta_subset_le F h' h hsub
  have hpow : (τ / C.wt P') ^ (1 - α) ≤ (τ / C.wt P) ^ (1 - α) := by
    apply Real.rpow_le_rpow (by have := C.wt_nonneg P'; positivity) _ (by linarith)
    gcongr
  have hδ : C.delta F _ h ≤ (τ / C.wt P) ^ (1 - α) + c₀ + 2 / (τ * C.valid.card) := by
    have := min_le_right 1 ((τ / C.wt P') ^ (1 - α))
    have e : 2 / (τ * (C.valid.card : ℝ)) = 2 * (1 / (τ * C.valid.card)) := by ring
    rw [e]
    linarith
  rw [gpot_eq_mul hτ hα1 hlow]
  nlinarith

variable {C}

/-- The case `j = 0`: by (H1) for a constant query `f = z ∉ Γ`, `SD(M|_{C ∈ B}; U) ≤ ε`. -/
lemma empSD_box_le {K : Fin t → Finset Q} {τ α ε θ : ℝ} (hτ : 0 < τ)
    (hV : C.valid ≠ univ) (H : LiftingHyps C K τ α ε θ) (B : Fin t → Finset Q)
    (hB : ∀ i, B i ⊆ K i) (hw : τ ≤ C.wt (box B)) : C.empSD (C.valid ∩ box B) ≤ ε := by
  obtain ⟨z, hz⟩ : ∃ z, z ∉ C.valid := by
    by_contra h
    push Not at h
    exact hV (Finset.eq_univ_of_forall h)
  have hz' : ∀ γ, Tamper.apply (fun i _ => z i) γ = z := fun _ => rfl
  have e : C.valid ∩ C.cellBot (box B) (fun i _ => z i) = C.valid ∩ box B := by
    ext γ
    simp only [cellBot, Finset.mem_inter, Finset.mem_filter, hz']
    constructor
    · rintro ⟨h1, h2, -⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, h2, fun h => hz (h ▸ h1), hz⟩
  have ew : C.wt (C.cellBot (box B) (fun i _ => z i)) = C.wt (box B) := by unfold wt; rw [e]
  have hpos : 0 < C.wt (box B) := hτ.trans_le hw
  rcases H.H1 B hB hw (fun i _ => z i) with h | h
  · rw [ew] at h; linarith
  · rw [ew, e, mul_comm ε] at h
    exact le_of_mul_le_mul_left h hpos

/-- Claim (6): for every box `B ⊆ K` with positive weight and every deterministic adversary with
at most `j` queries, `δ(A, B) ≤ min{1, (τ/ω(B))^{1-α}} + (j+1)ε + jθ₊`. -/
theorem delta_view_le {K : Fin t → Finset Q} {τ α ε θ : ℝ} (hτ : 0 < τ) (hα : 0 < α)
    (hα1 : α < 1) (hε : 0 ≤ ε) (hθ : 0 ≤ θ) (hV : C.valid ≠ univ)
    (H : LiftingHyps C K τ α ε θ) (μ₀ μ₁ : M) {Out : Type} {j : ℕ}
    (a : Algorithm (Tampering fun _ : Fin t => Q) (Answer (fun _ : Fin t => Q) M) Out j) :
    ∀ (B : Fin t → Finset Q), (∀ i, B i ⊆ K i) → ∀ h : (C.valid ∩ box B).Nonempty,
      C.delta (C.sview μ₀ μ₁ a) _ h ≤ min 1 ((τ / C.wt (box B)) ^ (1 - α)) +
        ((j + 1) * ε + j * (θ + 2 / (τ * C.valid.card))) := by
  classical
  -- the trivial case `ω(B) < τ`
  have htriv : ∀ (B : Fin t → Finset Q) (h : (C.valid ∩ box B).Nonempty) (F : Word t Q →
      List (Answer (fun _ : Fin t => Q) M)) (c : ℝ), 0 ≤ c → C.wt (box B) < τ →
      C.delta F _ h ≤ min 1 ((τ / C.wt (box B)) ^ (1 - α)) + c := by
    intro B h F c hc hlow
    have hV0 : (0 : ℝ) < C.valid.card := by
      obtain ⟨c, hc⟩ := h
      exact_mod_cast Finset.card_pos.2 ⟨c, (Finset.mem_inter.1 hc).1⟩
    have hw : 0 < C.wt (box B) := div_pos (by exact_mod_cast h.card_pos) hV0
    rw [min_eq_left (Real.one_le_rpow ((one_le_div hw).2 hlow.le) (by linarith))]
    linarith [C.delta_le_one F _ h]
  have hθp : 0 ≤ θ + 2 / (τ * (C.valid.card : ℝ)) := by positivity
  induction a with
  | @output j o =>
    intro B hB h
    by_cases hlow : C.wt (box B) < τ
    · exact htriv B h _ _ (by positivity) hlow
    push Not at hlow
    have h1 := C.delta_const (F := C.sview μ₀ μ₁ (.output o : Algorithm _ _ Out j)) h
      Finset.inter_subset_left [] (fun _ _ => rfl)
    have h2 := empSD_box_le hτ hV H B hB hlow
    have h3 : 0 ≤ min 1 ((τ / C.wt (box B)) ^ (1 - α)) :=
      le_min zero_le_one (Real.rpow_nonneg (div_nonneg hτ.le (C.wt_nonneg _)) _)
    have h4 : 0 ≤ (j : ℝ) * ε + j * (θ + 2 / (τ * C.valid.card)) := by positivity
    linarith
  | @query j f next ih =>
    intro B hB h
    by_cases hlow : C.wt (box B) < τ
    · exact htriv B h _ _ (by positivity) hlow
    push Not at hlow
    set Y := C.valid ∩ box B with hY
    set ω := C.wt (box B) with hω
    have hω0 : 0 < ω := hτ.trans_le hlow
    have hV0 : (0 : ℝ) < C.valid.card := by
      obtain ⟨c, hc⟩ := h
      exact_mod_cast Finset.card_pos.2 ⟨c, (Finset.mem_inter.1 hc).1⟩
    have hY0 : (0 : ℝ) < Y.card := by exact_mod_cast h.card_pos
    set G := C.ans μ₀ μ₁ f with hG
    set c₀ : ℝ := (j + 1) * ε + j * (θ + 2 / (τ * C.valid.card)) with hc₀
    have hc₀0 : 0 ≤ c₀ := by positivity
    set c₁ : ℝ := c₀ + 2 / (τ * C.valid.card) with hc₁
    have hc₁0 : 0 ≤ c₁ := by positivity
    -- the weight of the level set of the answer `a`
    set W : Answer (fun _ : Fin t => Q) M → ℝ :=
      fun a => ((Y.filter (fun c => G c = a)).card : ℝ) / C.valid.card with hW
    have hW0 : ∀ a, 0 ≤ W a := fun a => by positivity
    -- the level sets (Lemma 3.3(a))
    have hsame : Y.filter (fun c => G c = .same) = C.valid ∩ cbSame B f := by
      ext γ
      rw [Finset.mem_filter, hY, Finset.mem_inter, Finset.mem_inter]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, (C.ans_same_iff μ₀ μ₁ B f h2).1 h3⟩
      · rintro ⟨h1, h2⟩
        have h3 := (mem_cbSame.1 h2).1
        exact ⟨⟨h1, h3⟩, (C.ans_same_iff μ₀ μ₁ B f h3).2 h2⟩
    have hbot : Y.filter (fun c => G c = .bot) = C.valid ∩ C.cellBot (box B) f := by
      ext γ
      rw [Finset.mem_filter, hY, Finset.mem_inter, Finset.mem_inter]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, (C.ans_bot_iff μ₀ μ₁ _ f h2).1 h3⟩
      · rintro ⟨h1, h2⟩
        have h3 := (Finset.mem_filter.1 h2).1
        exact ⟨⟨h1, h3⟩, (C.ans_bot_iff μ₀ μ₁ _ f h3).2 h2⟩
    have hword : ∀ w ∈ C.valid, Y.filter (fun c => G c = .codeword w) =
        C.valid ∩ (cbTo B f w).erase w := by
      intro w hw
      ext γ
      rw [Finset.mem_filter, hY, Finset.mem_inter, Finset.mem_inter]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, (C.ans_word_iff μ₀ μ₁ B f h2 hw).1 h3⟩
      · rintro ⟨h1, h2⟩
        have h3 := (mem_cbTo.1 (Finset.mem_of_mem_erase h2)).1
        exact ⟨⟨h1, h3⟩, (C.ans_word_iff μ₀ μ₁ B f h3 hw).2 h2⟩
    -- the term of each level set
    set d : Answer (fun _ : Fin t => Q) M → ℝ := fun a =>
      if a = .bot then C.empSD (C.valid ∩ C.cellBot (box B) f)
      else gpot τ α (W a) / W a + c₁ with hd
    have hterm : ∀ (a : Answer (fun _ : Fin t => Q) M)
        (ha : (Y.filter (fun c => G c = a)).Nonempty),
        C.delta (C.sview μ₀ μ₁ (.query f next)) _ ha ≤ d a := by
      intro a ha
      by_cases hab : a = .bot
      · -- self-destruct: the rest of the view is constant
        subst hab
        obtain ⟨γ₀, hγ₀⟩ := ha
        have := C.delta_const (F := C.sview μ₀ μ₁ (.query f next)) ⟨γ₀, hγ₀⟩
          ((Finset.filter_subset _ _).trans Finset.inter_subset_left)
          (C.sview μ₀ μ₁ (.query f next) γ₀)
          (fun γ hγ => C.sview_query_dead μ₀ μ₁ f next γ γ₀ (Finset.mem_filter.1 hγ).2
            (Finset.mem_filter.1 hγ₀).2)
        simp only [hd, ite_true]
        refine this.trans (le_of_eq ?_)
        rw [hbot]
      · -- a surviving cell: the rest is the view of the adversary `next a`
        simp only [hd, if_neg hab]
        have hW1 : 0 < W a := div_pos (by exact_mod_cast ha.card_pos) hV0
        have h1 : C.delta (C.sview μ₀ μ₁ (.query f next)) _ ha ≤
            C.delta (C.sview μ₀ μ₁ (next a)) _ ha := by
          refine C.delta_comp_le (a :: ·) ha fun γ hγ => ?_
          have hγ' : C.ans μ₀ μ₁ f γ = a := (Finset.mem_filter.1 hγ).2
          rw [C.sview_query_alive μ₀ μ₁ f next γ (by rw [hγ']; exact hab), hγ']
        refine h1.trans ?_
        -- the box of the cell
        have key : ∀ (P : Finset (Word t Q)) (B' : Fin t → Finset Q), (∀ i, B' i ⊆ B i) →
            P ⊆ box B' → ((C.valid ∩ box B') \ (C.valid ∩ P)).card ≤ 1 →
            Y.filter (fun c => G c = a) = C.valid ∩ P →
            C.delta (C.sview μ₀ μ₁ (next a)) _ ha ≤ gpot τ α (W a) / W a + c₁ := by
          intro P B' hB' hP hP1 e
          have hP0 : (C.valid ∩ P).Nonempty := e ▸ ha
          have hB0 : (C.valid ∩ box B').Nonempty :=
            hP0.mono (Finset.inter_subset_inter_left hP)
          have hWP : W a = C.wt P := by simp only [hW, wt, e]
          have h2 := C.one_cell hτ hα hα1 hc₀0 (C.sview μ₀ μ₁ (next a)) hP hP1 hP0 hB0
            (ih a B' (fun i => (hB' i).trans (hB i)) hB0)
          have h3 : C.delta (C.sview μ₀ μ₁ (next a)) _ ha =
              C.delta (C.sview μ₀ μ₁ (next a)) _ hP0 := by congr 1
          rw [h3, hWP]
          rw [hWP] at hW1
          rw [div_add' _ _ _ hW1.ne', le_div_iff₀ hW1]
          linarith
        obtain ⟨γ₀, hγ₀⟩ := ha
        have hγa : C.ans μ₀ μ₁ f γ₀ = a := (Finset.mem_filter.1 hγ₀).2
        rcases C.ans_mem μ₀ μ₁ f γ₀ with h2 | h2 | ⟨w, hw, h2⟩
        · exact absurd (hγa.symm.trans h2) hab
        · have : a = .same := hγa.symm.trans h2
          subst this
          exact key _ (fixSide B f) (fun i => fixSide_subset i) subset_rfl (by simp) hsame
        · have : a = .codeword w := hγa.symm.trans h2
          subst this
          refine key _ (fun i => preSide B f i (w i)) (fun i => preSide_subset i _)
            (Finset.erase_subset _ _) ?_ (hword w hw)
          refine (Finset.card_le_card (t := {w}) fun γ hγ => ?_).trans (by simp)
          simp only [Finset.mem_sdiff, Finset.mem_inter, Finset.mem_erase, not_and] at hγ
          by_contra hne
          exact hγ.2 hγ.1.1 (by simpa using hne) hγ.1.2
    -- all the parts together: Lemma A.1(c)
    have hsplit : C.delta (C.sview μ₀ μ₁ (.query f next)) Y h ≤
        ∑ a ∈ Y.image G, ((Y.filter (fun c => G c = a)).card : ℝ) / Y.card * d a := by
      have := SD_unif_split Y h G (C.pairM (C.sview μ₀ μ₁ (.query f next)))
        (pairU (C.sview μ₀ μ₁ (.query f next))) d (fun a ha => by
          have := hterm a (by convert ha)
          unfold delta at this
          convert this)
      unfold delta
      convert this
    have hωY : ω = (Y.card : ℝ) / C.valid.card := rfl
    have hfrac : ∀ a, ((Y.filter (fun c => G c = a)).card : ℝ) / Y.card = W a / ω := by
      intro a
      simp only [hW, hωY]
      field_simp
    -- `∑_a ω(P_a) = ω(B)`
    have hsumW : ∑ a ∈ Y.image G, W a = ω := by
      simp only [hW, hωY]
      rw [← Finset.sum_div, ← Nat.cast_sum, ← Finset.card_eq_sum_card_image]
    have hWd : ∀ a, W a * d a = if a = .bot then
        C.wt (C.cellBot (box B) f) * C.empSD (C.valid ∩ C.cellBot (box B) f)
        else gpot τ α (W a) + c₁ * W a := by
      intro a
      by_cases hab : a = .bot
      · subst hab
        simp only [hd, ite_true, hW, hbot, wt]
      · simp only [hd, if_neg hab]
        rcases (hW0 a).eq_or_lt with h0 | h0
        · rw [← h0, gpot_zero hα]; simp
        · field_simp
    have hbotle : C.wt (C.cellBot (box B) f) * C.empSD (C.valid ∩ C.cellBot (box B) f) ≤
        ε * ω := by
      rcases H.H1 B hB hlow f with h1 | h1
      · rw [h1, zero_mul]; positivity
      · exact h1
    have hbot0 : 0 ≤ ε * ω := by positivity
    -- (H1) for the self-destruct part, (H2) for the surviving cells
    have hsum : ∑ a ∈ Y.image G, W a * d a ≤
        ε * ω + (τ ^ (1 - α) * ω ^ α + θ * ω) + c₁ * ω := by
      have e1 : ∀ a, W a * d a ≤ (if a = .bot then ε * ω else 0) +
          (if a = .bot then 0 else gpot τ α (W a)) + c₁ * W a := by
        intro a
        rw [hWd a]
        split_ifs
        · have := mul_nonneg hc₁0 (hW0 a); linarith
        · linarith
      refine (Finset.sum_le_sum fun a _ => e1 a).trans ?_
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hsumW]
      have e2 : ∑ a ∈ Y.image G, (if a = .bot then ε * ω else 0) ≤ ε * ω := by
        rw [Finset.sum_ite_eq']
        split_ifs <;> linarith
      have e3 : ∑ a ∈ Y.image G, (if a = .bot then 0 else gpot τ α (W a)) ≤
          τ ^ (1 - α) * ω ^ α + θ * ω := by
        have hsub : Y.image G ⊆ insert .bot (insert .same (C.valid.image .codeword)) := by
          intro a ha
          obtain ⟨γ, -, rfl⟩ := Finset.mem_image.1 ha
          rcases C.ans_mem μ₀ μ₁ f γ with h2 | h2 | ⟨w, hw, h2⟩
          · rw [hG, h2]; simp
          · rw [hG, h2]; simp
          · rw [hG, h2]; simp [hw]
        refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun a _ _ => ?_).trans ?_
        · split_ifs
          · exact le_rfl
          · exact gpot_nonneg hτ (hW0 a)
        rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp),
          Finset.sum_image (fun x _ y _ h => Answer.codeword.inj h)]
        simp only [ite_true, reduceCtorEq, if_false, zero_add]
        have hs : W .same = C.wt (cbSame B f) := by simp only [hW, wt, hsame]
        rw [hs, Finset.sum_congr rfl (fun w hw => by
          rw [show W (.codeword w) = C.wt ((cbTo B f w).erase w) by
            simp only [hW, wt, hword w hw]])]
        exact H.H2 B hB hlow f
      linarith
    refine hsplit.trans ?_
    have e4 : ∑ a ∈ Y.image G, ((Y.filter (fun c => G c = a)).card : ℝ) / Y.card * d a =
        (∑ a ∈ Y.image G, W a * d a) / ω := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hfrac]; ring
    rw [e4, div_le_iff₀ hω0]
    have hτω : τ / ω ≤ 1 := (div_le_one hω0).2 hlow
    have hmin : min 1 ((τ / ω) ^ (1 - α)) = (τ / ω) ^ (1 - α) :=
      min_eq_right (Real.rpow_le_one (by positivity) hτω (by linarith))
    have hg := (gpot_of_ge hτ hα1 hlow).symm.trans (gpot_eq_mul hτ hα1 hlow)
    rw [hmin]
    refine hsum.trans (le_of_eq ?_)
    rw [hg, hc₁, hc₀]
    push_cast
    ring

/-! ### From a random codeword to two messages -/

/-- Lemma 3.4 (lifting). Let `K` be a box that contains `Γ ≠ Σ^t`. If (H1) and (H2) hold for all
the boxes `B ⊆ K` with `ω(B) ≥ τ` and all `f`, then every `Γ_μ` is nonempty and, for every `q`, the
code is `(q, ε(q))`-secure against the super-strong oracle, where
`ε(q) = |ℳ| (τ^{1-α} + (q+2)ε + qθ₊)/(1 - |ℳ|ε)` and `θ₊ = θ + 2/(τ|Γ|)`. -/
theorem lifting (C : Decoder t Q M) (hΓ : C.valid.Nonempty) (hV : C.valid ≠ univ)
    (K : Fin t → Finset Q) (hK : C.valid ⊆ box K) {τ α ε θ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1)
    (hα : 0 < α) (hα1 : α < 1) (hε : 0 ≤ ε) (hθ : 0 ≤ θ) (hMε : Fintype.card M * ε < 1)
    (H : LiftingHyps C K τ α ε θ) :
    ∃ h : ∀ m, (C.cls m).Nonempty, ∀ q : ℕ, (C.code h).IsSecure .superStrong q
      (Fintype.card M * (τ ^ (1 - α) + (q + 2) * ε + q * (θ + 2 / (τ * C.valid.card))) /
        (1 - Fintype.card M * ε)) := by
  classical
  have hV0 : (0 : ℝ) < C.valid.card := by exact_mod_cast hΓ.card_pos
  have hKM : (0 : ℝ) < Fintype.card M := by exact_mod_cast Fintype.card_pos
  have hYK : C.valid ∩ box K = C.valid := Finset.inter_eq_left.2 hK
  have hwK : C.wt (box K) = 1 := by unfold wt; rw [hYK, div_self hV0.ne']
  -- `SD(M; U) ≤ ε`
  have h0 : SD ((unif C.valid hΓ).map C.dec) ((unifM (M := M)).map some) ≤ ε := by
    have := empSD_box_le hτ hV H K (fun _ => subset_rfl) (by rw [hwK]; exact hτ1)
    rw [hYK, C.empSD_eq_SD hΓ subset_rfl] at this
    exact this
  -- `π_μ := Pr[M = μ] ≥ 1/|ℳ| - ε`
  set π : M → ℝ := fun m => ((C.cls m).card : ℝ) / C.valid.card with hπ
  have hlab : ∀ m, C.labCount C.valid m = (C.cls m).card := by
    intro m
    unfold labCount
    congr 1
    ext c
    simp only [Finset.mem_filter, mem_cls, and_iff_right_iff_imp]
    exact fun hc => C.mem_valid.2 ⟨m, hc⟩
  have hπε : ∀ m, 1 / (Fintype.card M : ℝ) - ε ≤ π m := by
    intro m
    have h1 := event_le_add_SD ((unifM (M := M)).map some) ((unif C.valid hΓ).map C.dec) {some m}
    rw [PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_apply_singleton,
      unifM_map_some_toReal, unif_map_dec_toReal, hlab, SD_comm] at h1
    simp only [hπ]
    linarith
  have hεpos : 0 < 1 / (Fintype.card M : ℝ) - ε := by
    rw [sub_pos, lt_div_iff₀ hKM]; linarith
  have hne : ∀ m, (C.cls m).Nonempty := by
    intro m
    rw [← Finset.card_pos]
    have : 0 < π m := hεpos.trans_le (hπε m)
    simp only [hπ] at this
    by_contra h
    push Not at h
    rw [Nat.le_zero.1 h] at this
    simp at this
  refine ⟨hne, fun q => ?_⟩
  rw [Code.isSecure_iff_views]
  intro μ₀ μ₁ hμ a
  set F := C.sview μ₀ μ₁ a with hF
  change SD ((unif (C.cls μ₀) (hne μ₀)).map F) ((unif (C.cls μ₁) (hne μ₁)).map F) ≤ _
  set V := (unif C.valid hΓ).map F with hVdef
  set b : ℝ := τ ^ (1 - α) + (q + 1) * ε + q * (θ + 2 / (τ * C.valid.card)) with hb
  -- the claim for `K`: `SD((V, M); (V, U)) ≤ β`
  have h1 : SD ((unif C.valid hΓ).bind (C.pairM F)) ((unif C.valid hΓ).bind (pairU F)) ≤ b := by
    have hΓK : (C.valid ∩ box K).Nonempty := by rw [hYK]; exact hΓ
    have := delta_view_le hτ hα hα1 hε hθ hV H μ₀ μ₁ a K (fun _ => subset_rfl) hΓK
    rw [hwK, div_one] at this
    have e : C.delta F _ hΓK = C.delta F _ hΓ := by
      congr 1
    rw [e] at this
    unfold delta at this
    have := min_le_right 1 (τ ^ (1 - α))
    linarith
  -- an independent copy `M*` of `M`: `SD((V, U); (V, M*)) ≤ ε`
  set R' := (unif C.valid hΓ).bind fun c =>
    ((unif C.valid hΓ).map C.dec).map fun o => (F c, o) with hR'
  have h2 : SD ((unif C.valid hΓ).bind (pairU F)) R' ≤ ε := by
    refine SD_bind_le _ _ _ fun c _ => ?_
    have : pairU (M := M) F c = ((unifM (M := M)).map some).map fun o => (F c, o) := by
      rw [PMF.map_comp]; rfl
    rw [this]
    refine (SD_map_le _ _ _).trans ?_
    rw [SD_comm]; exact h0
  have h3 : SD ((unif C.valid hΓ).bind (C.pairM F)) R' ≤ b + ε :=
    (SD_triangle _ ((unif C.valid hΓ).bind (pairU F)) _).trans (add_le_add h1 h2)
  -- condition on the second component: `∑_μ π_μ SD(V|_{M = μ}; V) ≤ β + ε`
  have h4 : ∑ m, π m * SD ((unif (C.cls m) (hne m)).map F) V ≤ b + ε := by
    refine le_trans ?_ ((SD_map_le _ _ Prod.swap).trans h3)
    rw [SD_pair, Fintype.sum_option]
    refine le_trans (le_of_eq ?_) (le_add_of_nonneg_left
      (mul_nonneg (by norm_num) (tsum_nonneg fun _ => abs_nonneg _)))
    refine Finset.sum_congr rfl fun m _ => ?_
    have hc : (0 : ℝ) < (C.cls m).card := by exact_mod_cast (hne m).card_pos
    have hπ0 : 0 ≤ π m := by simp only [hπ]; positivity
    unfold SD
    rw [mul_left_comm, ← tsum_mul_left]
    congr 1
    refine tsum_congr fun v => ?_
    have e1 : ((((unif C.valid hΓ).bind (C.pairM F)).map Prod.swap) (some m, v)).toReal =
        π m * (((unif (C.cls m) (hne m)).map F) v).toReal := by
      rw [PMF.map_bind]
      change _ = π m * (((unif (C.cls m) (hne m)).bind (fun c => PMF.pure (F c))) v).toReal
      rw [unif_bind_toReal, unif_bind_toReal, ← mul_assoc]
      have : π m * ((C.cls m).card : ℝ)⁻¹ = (C.valid.card : ℝ)⁻¹ := by
        simp only [hπ]; field_simp
      rw [this]
      congr 1
      rw [← Finset.sum_subset (C.cls_subset m)]
      · refine Finset.sum_congr rfl fun c hc => ?_
        rw [pairM, PMF.pure_map, PMF.pure_apply, PMF.pure_apply, C.mem_cls.1 hc]
        by_cases hv : v = F c <;> simp [Prod.swap, hv]
      · intro c _ hc
        rw [pairM, PMF.pure_map, PMF.pure_apply, if_neg]
        · simp
        · intro h
          simp only [Prod.swap, Prod.mk.injEq] at h
          exact hc (C.mem_cls.2 h.1.symm)
    have e2 : ((R'.map Prod.swap) (some m, v)).toReal = π m * (V v).toReal := by
      rw [hR', PMF.map_bind, hVdef]
      change _ = π m * (((unif C.valid hΓ).bind (fun c => PMF.pure (F c))) v).toReal
      rw [unif_bind_toReal, unif_bind_toReal, mul_left_comm]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [PMF.map_comp, PMF.pure_apply]
      have hπm : (((unif C.valid hΓ).map C.dec) (some m)).toReal = π m := by
        rw [unif_map_dec_toReal, hlab]
      rw [PMF.map_apply]
      by_cases hv : v = F c
      · rw [if_pos hv, ENNReal.toReal_one, mul_one, ← hπm]
        congr 1
        rw [tsum_eq_single (some m)]
        · simp [hv]
        · intro o ho
          rw [if_neg]
          intro h
          simp only [Function.comp, Prod.swap, Prod.mk.injEq] at h
          exact ho h.1.symm
      · rw [if_neg hv, ENNReal.toReal_zero, mul_zero]
        rw [ENNReal.tsum_eq_zero.2, ENNReal.toReal_zero]
        intro o
        rw [if_neg]
        intro h
        simp only [Function.comp, Prod.swap, Prod.mk.injEq] at h
        exact hv h.2
    rw [e1, e2, ← mul_sub, abs_mul, abs_of_nonneg hπ0]
  -- two of the terms
  have h5 : (1 / (Fintype.card M : ℝ) - ε) * (SD ((unif (C.cls μ₀) (hne μ₀)).map F) V +
      SD ((unif (C.cls μ₁) (hne μ₁)).map F) V) ≤ b + ε := by
    refine le_trans ?_ h4
    have hsub : ({μ₀, μ₁} : Finset M) ⊆ univ := Finset.subset_univ _
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hsub fun m _ _ =>
      mul_nonneg (hεpos.le.trans (hπε m)) (SD_nonneg _ _))
    rw [Finset.sum_pair hμ, mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right (hπε μ₀) (SD_nonneg _ _))
      (mul_le_mul_of_nonneg_right (hπε μ₁) (SD_nonneg _ _))
  have h6 := SD_triangle ((unif (C.cls μ₀) (hne μ₀)).map F) V ((unif (C.cls μ₁) (hne μ₁)).map F)
  rw [SD_comm V] at h6
  refine h6.trans ?_
  have h7 : 0 < 1 - (Fintype.card M : ℝ) * ε := by linarith
  rw [le_div_iff₀ h7]
  have h8 := mul_le_mul_of_nonneg_left h5 hKM.le
  have e9 : (Fintype.card M : ℝ) * ((1 / (Fintype.card M : ℝ) - ε) *
      (SD ((unif (C.cls μ₀) (hne μ₀)).map F) V + SD ((unif (C.cls μ₁) (hne μ₁)).map F) V)) =
      (SD ((unif (C.cls μ₀) (hne μ₀)).map F) V + SD ((unif (C.cls μ₁) (hne μ₁)).map F) V) *
        (1 - Fintype.card M * ε) := by field_simp
  rw [e9] at h8
  refine h8.trans (le_of_eq ?_)
  rw [hb]; ring

end Decoder

end Cnmc
