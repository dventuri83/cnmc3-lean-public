/-
# Decoupled degree-two sums (Lemma D.4)
-/
import CnmcLean.ThreeState.RandomSet

open Finset

namespace Cnmc

namespace ThreeState

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The graph with edges `{q, φ q}` is 3-colourable. -/
lemma exists_three_colouring (φ : α → α) :
    ∃ col : α → Fin 3, ∀ q, φ q ≠ q → col q ≠ col (φ q) := by
  suffices h : ∀ n, ∀ S : Finset α, S.card = n →
      ∃ col : α → Fin 3, ∀ q ∈ S, φ q ∈ S → φ q ≠ q → col q ≠ col (φ q) by
    obtain ⟨col, hcol⟩ := h _ univ rfl
    exact ⟨col, fun q hq => hcol q (mem_univ _) (mem_univ _) hq⟩
  intro n
  induction n with
  | zero =>
    intro S hS
    exact ⟨fun _ => 0, fun q hq => by simp [Finset.card_eq_zero.1 hS] at hq⟩
  | succ n ih =>
    intro S hS
    -- a vertex with at most one preimage in `S`
    obtain ⟨v, hv, hdeg⟩ : ∃ v ∈ S, (S.filter (fun q => φ q = v)).card ≤ 1 := by
      by_contra hcon
      push Not at hcon
      have h1 : ∑ v ∈ S, (S.filter (fun q => φ q = v)).card ≤ S.card := by
        rw [← Finset.card_biUnion]
        · exact Finset.card_le_card (Finset.biUnion_subset.2 fun v _ => Finset.filter_subset _ _)
        · intro a _ b _ hab
          simp only [Function.onFun, Finset.disjoint_left, Finset.mem_filter]
          rintro x ⟨_, hx⟩ ⟨_, hx'⟩
          exact hab (hx.symm.trans hx')
      have h2 : ∑ _v ∈ S, 2 ≤ ∑ v ∈ S, (S.filter (fun q => φ q = v)).card :=
        Finset.sum_le_sum fun v hv => hcon v hv
      rw [Finset.sum_const, smul_eq_mul] at h2
      omega
    obtain ⟨col, hcol⟩ := ih (S.erase v) (by rw [Finset.card_erase_of_mem hv, hS]; rfl)
    -- the colour of the only possible preimage
    obtain ⟨c₁, hc₁⟩ : ∃ c₁ : Fin 3, ∀ q ∈ S, φ q = v → col q = c₁ := by
      rcases (S.filter (fun q => φ q = v)).eq_empty_or_nonempty with he | ⟨q₀, hq₀⟩
      · exact ⟨0, fun q hq hqv => absurd hqv (Finset.filter_eq_empty_iff.1 he hq)⟩
      · refine ⟨col q₀, fun q hq hqv => ?_⟩
        rw [Finset.card_le_one.1 hdeg q (Finset.mem_filter.2 ⟨hq, hqv⟩) q₀ hq₀]
    obtain ⟨c, hc1, hc2⟩ : ∃ c : Fin 3, c ≠ c₁ ∧ c ≠ col (φ v) := by
      have h3 : ∀ a b : Fin 3, ∃ c : Fin 3, c ≠ a ∧ c ≠ b := by decide
      exact h3 _ _
    refine ⟨Function.update col v c, fun q hq hφ hne => ?_⟩
    by_cases hqv : q = v
    · subst hqv
      rw [Function.update_self, Function.update_of_ne hne]
      exact hc2
    · rw [Function.update_of_ne hqv]
      by_cases hφv : φ q = v
      · rw [hφv, Function.update_self, hc₁ q hq hφv]
        exact hc1.symm
      · rw [Function.update_of_ne hφv]
        exact hcol q (Finset.mem_erase.2 ⟨hqv, hq⟩) (Finset.mem_erase.2 ⟨hφv, hφ⟩) hne

/-- Lemma D.4 (decoupled degree-two sums). The number of `q ∈ Q₀` with `q, φ q ∈ A` exceeds
`6 h s` while `|A ∩ Q₀| ≤ T` and every fibre `{q ∈ Q₀ ∩ A : φ q = w}` has at most `h` points,
with probability at most `6 e^{-s}`, provided `e² p T ≤ h s`. -/
theorem decouple {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (Q₀ : Finset α) (φ : α → α)
    (hφ : ∀ q ∈ Q₀, φ q ≠ q) {h s T : ℝ} (hh : 0 < h) (hs : Real.exp 2 * (p * T) ≤ h * s) :
    Pr p (fun A => 6 * (h * s) < ((Q₀.filter (fun q => q ∈ A ∧ φ q ∈ A)).card : ℝ) ∧
      ((A ∩ Q₀).card : ℝ) ≤ T ∧
      ∀ w, (((A ∩ Q₀).filter (fun q => φ q = w)).card : ℝ) ≤ h) ≤ 6 * Real.exp (-s) := by
  classical
  obtain ⟨col, hcol⟩ := exists_three_colouring φ
  -- ordered pairs of distinct colours
  let I : Finset (Fin 3 × Fin 3) := univ.filter (fun x => x.1 ≠ x.2)
  have hI : I.card = 6 := by decide
  let K : Fin 3 → Finset α := fun a => univ.filter (fun q => col q = a)
  let cnt : Fin 3 → Finset α → α → ℝ := fun a A w =>
    (((A ∩ Q₀).filter (fun q => φ q = w ∧ col q = a)).card : ℝ)
  let Zab : Fin 3 × Fin 3 → Finset α → ℝ := fun x A =>
    ∑ w ∈ A, if col w = x.2 then min (cnt x.1 A w) h else 0
  let Bad : Fin 3 × Fin 3 → Finset α → Prop := fun x A =>
    h * s ≤ Zab x A ∧ (((A ∩ Q₀).filter (fun q => col q = x.1)).card : ℝ) ≤ T
  -- each term has small probability
  have hBad : ∀ x ∈ I, Pr p (Bad x) ≤ Real.exp (-s) := by
    rintro ⟨a, b⟩ hx
    have hab : a ≠ b := (Finset.mem_filter.1 hx).2
    refine Pr_le_of_cond hp hp1 (K a) _ _ fun A₁ => ?_
    -- the sums over `K a` only depend on `A₁`
    have hfix : ∀ A : Finset α, ∀ w,
        cnt a ((A₁ ∩ K a) ∪ (A \ K a)) w = cnt a A₁ w := by
      intro A w
      simp only [cnt]
      congr 2
      ext q
      simp only [K, Finset.mem_filter, Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff,
        Finset.mem_univ, true_and]
      tauto
    have hfix' : ∀ A : Finset α,
        ((((A₁ ∩ K a) ∪ (A \ K a)) ∩ Q₀).filter (fun q => col q = a)) =
          (A₁ ∩ Q₀).filter (fun q => col q = a) := by
      intro A
      ext q
      simp only [K, Finset.mem_filter, Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff,
        Finset.mem_univ, true_and]
      tauto
    by_cases hT : (((A₁ ∩ Q₀).filter (fun q => col q = a)).card : ℝ) ≤ T
    swap
    · refine le_trans (le_of_eq ?_) (Real.exp_pos _).le
      refine Finset.sum_eq_zero fun A _ => ite_eq_right ?_
      rintro ⟨-, h2⟩
      rw [hfix' A] at h2
      exact hT h2
    let c : α → ℝ := fun w => if col w = b then min (cnt a A₁ w) h / h else 0
    have hcnt0 : ∀ w, 0 ≤ cnt a A₁ w := fun w => Nat.cast_nonneg _
    have hc0 : ∀ w, 0 ≤ c w := by
      intro w; simp only [c]; split_ifs
      · exact div_nonneg (le_min (hcnt0 w) hh.le) hh.le
      · exact le_rfl
    have hc1 : ∀ w, c w ≤ 1 := by
      intro w; simp only [c]; split_ifs
      · exact (div_le_one hh).2 (min_le_right _ _)
      · exact zero_le_one
    have hsumcnt : ∑ w, cnt a A₁ w = (((A₁ ∩ Q₀).filter (fun q => col q = a)).card : ℝ) := by
      simp only [cnt]
      rw [← Nat.cast_sum, Finset.card_eq_sum_card_fiberwise (f := φ) (t := univ)
        (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))]
      congr 1
      refine Finset.sum_congr rfl fun w _ => ?_
      congr 1
      ext q; simp only [Finset.mem_filter]; tauto
    have hsumc : ∑ w, c w ≤ T / h := by
      calc ∑ w, c w ≤ ∑ w, cnt a A₁ w / h := by
            refine Finset.sum_le_sum fun w _ => ?_
            simp only [c]; split_ifs
            · exact div_le_div_of_nonneg_right (min_le_left _ _) hh.le
            · exact div_nonneg (hcnt0 w) hh.le
        _ ≤ T / h := by
            rw [← Finset.sum_div, hsumcnt]
            exact div_le_div_of_nonneg_right hT hh.le
    have hmean : Real.exp 2 * (p * ∑ w, c w) ≤ s := by
      have h1 : Real.exp 2 * (p * ∑ w, c w) ≤ Real.exp 2 * (p * (T / h)) := by gcongr
      refine h1.trans ?_
      rw [show Real.exp 2 * (p * (T / h)) = Real.exp 2 * (p * T) / h by ring, div_le_iff₀ hh]
      linarith
    refine (Pr_mono hp hp1 fun A hA => ?_).trans (chernoff hp hp1 c hc0 hc1 hmean)
    obtain ⟨h1, -⟩ := hA
    simp only [Zab, hfix] at h1
    -- only points of colour `b` count, and they lie in `A ∖ K a`
    have h2 : (∑ w ∈ (A₁ ∩ K a) ∪ (A \ K a), if col w = b then min (cnt a A₁ w) h else 0) ≤
        ∑ w ∈ A, if col w = b then min (cnt a A₁ w) h else 0 := by
      rw [← Finset.sum_filter, ← Finset.sum_filter]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun w _ _ => le_min (hcnt0 w) hh.le
      intro w hw
      simp only [K, Finset.mem_filter, Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff,
        Finset.mem_univ, true_and] at hw ⊢
      obtain ⟨h | h, hb⟩ := hw
      · exact absurd (h.2.symm.trans hb) hab
      · exact ⟨h.1, hb⟩
    have h3 : (∑ w ∈ A, if col w = b then min (cnt a A₁ w) h else 0) = h * ∑ w ∈ A, c w := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      simp only [c]; split_ifs
      · field_simp
      · simp
    have h4 : h * s ≤ h * ∑ w ∈ A, c w := by rw [← h3]; exact h1.trans h2
    exact le_of_mul_le_mul_left h4 hh
  -- the event is contained in the union of the six events
  refine (Pr_mono (P' := fun A => ∃ x ∈ I, Bad x A) hp hp1 fun A hA => ?_).trans
    ((Pr_exists_le hp hp1 I Bad).trans ?_)
  · obtain ⟨hZ, hT, hw⟩ := hA
    by_contra hcon
    push Not at hcon
    have hTa : ∀ a, (((A ∩ Q₀).filter (fun q => col q = a)).card : ℝ) ≤ T := fun a =>
      le_trans (by exact_mod_cast Finset.card_filter_le _ _) hT
    have hZab : ∀ x ∈ I, Zab x A ≤ h * s := by
      intro x hx
      by_contra hlt
      push Not at hlt
      exact hcon x hx ⟨hlt.le, hTa x.1⟩
    have hZeq : ((Q₀.filter (fun q => q ∈ A ∧ φ q ∈ A)).card : ℝ) ≤ ∑ x ∈ I, Zab x A := by
      have hle : ∀ a w, cnt a A w ≤ h := fun a w => by
        refine le_trans ?_ (hw w)
        simp only [cnt]
        exact_mod_cast Finset.card_le_card fun q hq => by
          simp only [Finset.mem_filter] at hq ⊢; tauto
      have hsub : Q₀.filter (fun q => q ∈ A ∧ φ q ∈ A) ⊆
          I.biUnion fun x => (A.filter (fun w => col w = x.2)).biUnion fun w =>
            (A ∩ Q₀).filter (fun q => φ q = w ∧ col q = x.1) := by
        intro q hq
        obtain ⟨hq0, hqA, hφA⟩ := Finset.mem_filter.1 hq
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_inter]
        exact ⟨(col q, col (φ q)), Finset.mem_filter.2 ⟨mem_univ _, hcol q (hφ q hq0)⟩,
          φ q, ⟨hφA, rfl⟩, ⟨hqA, hq0⟩, rfl, rfl⟩
      have h1 := (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans
        (Finset.sum_le_sum fun x _ => Finset.card_biUnion_le))
      refine (Nat.cast_le.2 h1).trans (le_of_eq ?_)
      push_cast
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [Zab]
      rw [← Finset.sum_filter]
      exact Finset.sum_congr rfl fun w _ => (min_eq_left (hle x.1 w)).symm
    have h6 : ∑ x ∈ I, Zab x A ≤ 6 * (h * s) := by
      refine (Finset.sum_le_sum hZab).trans (le_of_eq ?_)
      rw [Finset.sum_const, hI]; simp
    linarith
  · refine (Finset.sum_le_sum hBad).trans (le_of_eq ?_)
    rw [Finset.sum_const, hI]; simp

end ThreeState

end Cnmc
