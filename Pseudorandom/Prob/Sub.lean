/-
# Smaller weights: the formal version of "we proceed as if `V` is uniform, which only adds `δ` to
the error" [Li23, proof of Lemma 5.1], [Chattopadhyay16, Ch. 3]

* `dev_lipschitz`: the distance from uniform moves by at most the `ℓ₁` distance of the weights;
* `markov_mul`: reweighting by a function of one side and of the conditioning keeps `A ↔ Z ↔ B`;
* `exists_cap`: if `V = g(B, Z)` is `δ`-close to uniform given `Z`, some weights `P' ≤ P`, obtained
  by such a reweighting, lose mass at most `δ` and give `V` min-entropy `log|range V| - 2` given `Z`.
-/
import Pseudorandom.Prob.Fix

open Finset

namespace Prob

variable {Ω α β ρ ζ κ : Type*} [Fintype Ω] [Fintype α] [DecidableEq α] [Fintype β]
  [DecidableEq β] [Fintype ρ] [DecidableEq ρ] [Fintype ζ] [DecidableEq ζ] [Fintype κ]
  [DecidableEq κ]

lemma law_sub_abs (P P' : Ω → ℝ) (X : Ω → α) (x : α) :
    |law P X x - law P' X x| ≤ law (fun ω => |P ω - P' ω|) X x := by
  unfold law
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun ω _ => ?_)
  split_ifs <;> simp

lemma sum_law_abs (P P' : Ω → ℝ) (X : Ω → α) :
    ∑ x, law (fun ω => |P ω - P' ω|) X x = ∑ ω, |P ω - P' ω| := sum_law _ X

/-- The distance from uniform is `1`-Lipschitz in the weights. -/
lemma dev_lipschitz [Nonempty ρ] (P P' : Ω → ℝ) (R : Ω → ρ) (C : Ω → ζ) :
    dev P R C ≤ dev P' R C + ∑ ω, |P ω - P' ω| := by
  unfold dev
  set D : Ω → ℝ := fun ω => |P ω - P' ω|
  have hρ : (0 : ℝ) < Fintype.card ρ := by exact_mod_cast Fintype.card_pos
  have key : ∀ r c, |law P (fun ω => (R ω, C ω)) (r, c) - law P C c / Fintype.card ρ| ≤
      |law P' (fun ω => (R ω, C ω)) (r, c) - law P' C c / Fintype.card ρ| +
        (law D (fun ω => (R ω, C ω)) (r, c) + law D C c / Fintype.card ρ) := by
    intro r c
    have h1 : |law P (fun ω => (R ω, C ω)) (r, c) - law P' (fun ω => (R ω, C ω)) (r, c)| ≤
        law D (fun ω => (R ω, C ω)) (r, c) := law_sub_abs P P' (fun ω => (R ω, C ω)) (r, c)
    have h2 : |law P C c - law P' C c| ≤ law D C c := law_sub_abs P P' C c
    have h3 : |law P C c / Fintype.card ρ - law P' C c / Fintype.card ρ| ≤
        law D C c / Fintype.card ρ := by
      rw [← sub_div, abs_div, abs_of_pos hρ]; exact div_le_div_of_nonneg_right h2 hρ.le
    calc _ = |(law P' (fun ω => (R ω, C ω)) (r, c) - law P' C c / Fintype.card ρ) +
          ((law P (fun ω => (R ω, C ω)) (r, c) - law P' (fun ω => (R ω, C ω)) (r, c)) -
            (law P C c / Fintype.card ρ - law P' C c / Fintype.card ρ))| := by ring_nf
      _ ≤ _ := by
          refine (abs_add_le _ _).trans (add_le_add (le_refl _) ?_)
          exact (abs_sub _ _).trans (add_le_add h1 h3)
  have hD1 : ∑ r, ∑ c, law D (fun ω => (R ω, C ω)) (r, c) = ∑ ω, D ω := sum_law_pair D R C
  have hD2 : ∑ _r : ρ, ∑ c, law D C c / Fintype.card ρ = ∑ ω, D ω := sum_unif D C
  have := sum_le_sum fun r (_ : r ∈ univ) => sum_le_sum fun c (_ : c ∈ univ) => key r c
  simp only [sum_add_distrib] at this
  rw [hD1, hD2] at this
  linarith

/-- For smaller weights the `ℓ₁` distance is the difference of the masses. -/
lemma sum_abs_sub_of_le {P P' : Ω → ℝ} (h : ∀ ω, P' ω ≤ P ω) :
    ∑ ω, |P ω - P' ω| = mass P - mass P' := by
  unfold mass; rw [← sum_sub_distrib]
  exact sum_congr rfl fun ω _ => abs_of_nonneg (sub_nonneg.2 (h ω))

/-- Multiplying the weights by a nonnegative function of `Y` keeps `X` and `Y` independent. -/
lemma indep_mul {Q : Ω → ℝ} (hQ : ∀ ω, 0 ≤ Q ω) {X : Ω → α} {Y : Ω → β} (h : β → ℝ)
    (hI : Indep Q X Y) : Indep (fun ω => Q ω * h (Y ω)) X Y := by
  have e1 : ∀ x y, law (fun ω => Q ω * h (Y ω)) (fun ω => (X ω, Y ω)) (x, y) =
      law Q (fun ω => (X ω, Y ω)) (x, y) * h y := by
    intro x y; unfold law; rw [sum_mul]
    exact sum_congr rfl fun ω _ => by
      by_cases hω : (X ω, Y ω) = (x, y)
      · have hy : Y ω = y := (Prod.ext_iff.1 hω).2
        rw [if_pos hω, if_pos hω]; simp only [hy]
      · rw [if_neg hω, if_neg hω, zero_mul]
  have e2 : ∀ y, law (fun ω => Q ω * h (Y ω)) Y y = law Q Y y * h y := by
    intro y; unfold law; rw [sum_mul]
    exact sum_congr rfl fun ω _ => by
      by_cases hω : Y ω = y
      · rw [if_pos hω, if_pos hω]; simp only [hω]
      · rw [if_neg hω, if_neg hω, zero_mul]
  have e3 : ∀ x, law (fun ω => Q ω * h (Y ω)) X x =
      ∑ y, law Q (fun ω => (X ω, Y ω)) (x, y) * h y := by
    intro x; rw [← law_fst (fun ω => Q ω * h (Y ω)) X Y x]
    exact sum_congr rfl fun y _ => e1 x y
  have e4 : mass (fun ω => Q ω * h (Y ω)) = ∑ y, law Q Y y * h y := by
    unfold mass; rw [← sum_law (fun ω => Q ω * h (Y ω)) Y]
    exact sum_congr rfl fun y _ => e2 y
  intro x y
  rw [e1, e2, e3, e4]
  by_cases hM : mass Q = 0
  · simp [law_eq_zero_of_mass_zero hQ hM]
  · refine mul_right_cancel₀ hM ?_
    have hs : (∑ y', law Q (fun ω => (X ω, Y ω)) (x, y') * h y') * mass Q =
        law Q X x * ∑ y', law Q Y y' * h y' := by
      rw [sum_mul, mul_sum]
      exact sum_congr rfl fun y' _ => by
        rw [show law Q (fun ω => (X ω, Y ω)) (x, y') * h y' * mass Q =
          (law Q (fun ω => (X ω, Y ω)) (x, y') * mass Q) * h y' by ring, hI x y']; ring
    linear_combination (h y * ∑ y', law Q Y y' * h y') * hI x y - (law Q Y y * h y) * hs

/-- Reweighting by a nonnegative function of `(B, Z)` keeps `A ↔ Z ↔ B`. -/
lemma markov_mul {P : Ω → ℝ} (hP : ∀ ω, 0 ≤ P ω) {A : Ω → α} {Z : Ω → ζ} {B : Ω → β}
    (w : β → ζ → ℝ) (hM : Markov P A Z B) : Markov (fun ω => P ω * w (B ω) (Z ω)) A Z B := by
  intro z
  have e : fib (fun ω => P ω * w (B ω) (Z ω)) Z z = fun ω => fib P Z z ω * (fun b => w b z) (B ω) := by
    funext ω; unfold fib; split_ifs with h
    · simp [h]
    · simp
  rw [e]
  exact indep_mul (fib_nonneg hP Z z) (fun b => w b z) (hM z)

lemma sum_pos_part {ι : Type*} (s : Finset ι) (a : ι → ℝ) (h : ∑ i ∈ s, a i = 0) :
    ∑ i ∈ s, max (a i) 0 = (1 / 2) * ∑ i ∈ s, |a i| := by
  have : ∀ i, max (a i) 0 = (1 / 2) * (|a i| + a i) := fun i => by
    rcases le_total 0 (a i) with hi | hi
    · rw [max_eq_left hi, abs_of_nonneg hi]; ring
    · rw [max_eq_right hi, abs_of_nonpos hi]; ring
  simp only [this, ← mul_sum, sum_add_distrib, h, add_zero]

/-- "Proceed as if `V` were uniform": if `V = g(B, Z)` is `δ`-close to uniform given `Z`, there
are smaller weights `P' = P·w(B, Z)` that lose mass at most `δ` (absolute) and on which `V` has
min-entropy `log |κ| - 2` given `Z`. -/
lemma exists_cap [Nonempty κ] {P : Ω → ℝ} (hP : ∀ ω, 0 ≤ P ω) {A : Ω → α} {Z : Ω → ζ}
    {B : Ω → β} (hM : Markov P A Z B) {V : Ω → κ} (gV : β → ζ → κ)
    (hV : ∀ ω, V ω = gV (B ω) (Z ω)) {D : ℝ} (hδ : dev P V Z ≤ D) (hδ2 : 2 * D ≤ mass P) :
    ∃ w : β → ζ → ℝ, (∀ b z, 0 ≤ w b z ∧ w b z ≤ 1) ∧
      mass P - mass (fun ω => P ω * w (B ω) (Z ω)) ≤ D ∧
      Markov (fun ω => P ω * w (B ω) (Z ω)) A Z B ∧
      CondMinEnt (fun ω => P ω * w (B ω) (Z ω)) V Z (Real.logb 2 (Fintype.card κ) - 2) := by
  classical
  have hκ : (0 : ℝ) < Fintype.card κ := by exact_mod_cast Fintype.card_pos
  set L : κ → ζ → ℝ := fun q z => law P (fun ω => (V ω, Z ω)) (q, z) with hL
  set c : ζ → ℝ := fun z => 2 * law P Z z / Fintype.card κ with hc
  set w0 : κ → ζ → ℝ := fun q z => if L q z ≤ c z then 1 else c z / L q z with hw0
  set w : β → ζ → ℝ := fun b z => w0 (gV b z) z with hw
  have hc0 : ∀ z, 0 ≤ c z := fun z =>
    div_nonneg (mul_nonneg zero_le_two (law_nonneg hP Z z)) hκ.le
  have hL0 : ∀ q z, 0 ≤ L q z := fun q z => law_nonneg hP _ _
  have hw01 : ∀ q z, 0 ≤ w0 q z ∧ w0 q z ≤ 1 := by
    intro q z; simp only [hw0]
    split_ifs with h
    · exact ⟨zero_le_one, le_rfl⟩
    · push_neg at h
      have hLpos : 0 < L q z := lt_of_le_of_lt (hc0 z) h
      exact ⟨div_nonneg (hc0 z) hLpos.le, (div_le_one hLpos).2 h.le⟩
  set P' : Ω → ℝ := fun ω => P ω * w (B ω) (Z ω) with hP'
  -- the law of `(V, Z)` under the new weights is `min (L, c)`
  have hlaw : ∀ q z, law P' (fun ω => (V ω, Z ω)) (q, z) = L q z * w0 q z := by
    intro q z
    simp only [hL, law, sum_mul]
    refine sum_congr rfl fun ω _ => ?_
    by_cases h : (V ω, Z ω) = (q, z)
    · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
      simp only at h1 h2
      rw [if_pos h, if_pos h]
      have hg : gV (B ω) z = q := by rw [← h2, ← hV ω, h1]
      show P ω * w0 (gV (B ω) (Z ω)) (Z ω) = P ω * w0 q z
      rw [h2, hg]
    · rw [if_neg h, if_neg h, zero_mul]
  have hmin : ∀ q z, L q z * w0 q z = min (L q z) (c z) := by
    intro q z; simp only [hw0]
    split_ifs with h
    · rw [mul_one, min_eq_left h]
    · push_neg at h
      have hLpos : 0 < L q z := lt_of_le_of_lt (hc0 z) h
      rw [min_eq_right h.le]; field_simp
  have hlost : mass P - mass P' ≤ D := by
    have hm' : mass P' = ∑ z, ∑ q, min (L q z) (c z) := by
      unfold mass; rw [← sum_law P' (fun ω => (V ω, Z ω)), Fintype.sum_prod_type, sum_comm]
      exact sum_congr rfl fun z _ => sum_congr rfl fun q _ => by rw [hlaw, hmin]
    have hm : mass P = ∑ z, ∑ q, L q z := by
      unfold mass; rw [← sum_law P (fun ω => (V ω, Z ω)), Fintype.sum_prod_type, sum_comm]
    have hz : ∀ z, ∑ q, L q z - ∑ q, min (L q z) (c z) ≤
        (1 / 2) * ∑ q, |L q z - law P Z z / Fintype.card κ| := by
      intro z
      rw [← sum_sub_distrib, ← sum_pos_part]
      · refine sum_le_sum fun q _ => ?_
        have : law P Z z / Fintype.card κ ≤ c z := by
          simp only [hc]; rw [mul_div_assoc]
          have := div_nonneg (law_nonneg hP Z z) hκ.le; linarith
        rcases le_total (L q z) (c z) with h | h
        · rw [min_eq_left h, sub_self]; exact le_max_right _ _
        · rw [min_eq_right h]; exact (by linarith : L q z - c z ≤ L q z - law P Z z / Fintype.card κ).trans (le_max_left _ _)
      · rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
        have : ∑ q, L q z = law P Z z := law_snd P V Z z
        rw [this]; field_simp; ring
    have hdev : dev P V Z = ∑ z, (1 / 2) * ∑ q, |L q z - law P Z z / Fintype.card κ| := by
      unfold dev; rw [sum_comm, mul_sum]
    have hdiff : mass P - mass P' = ∑ z, (∑ q, L q z - ∑ q, min (L q z) (c z)) := by
      rw [hm', hm, ← sum_sub_distrib]
    rw [hdiff]
    calc _ ≤ ∑ z, (1 / 2) * ∑ q, |L q z - law P Z z / Fintype.card κ| := sum_le_sum fun z _ => hz z
      _ = dev P V Z := hdev.symm
      _ ≤ _ := hδ
  refine ⟨w, fun b z => hw01 _ _, hlost, markov_mul hP w hM, ?_⟩
  · -- min-entropy
    refine ⟨c, fun q z => ?_, ?_⟩
    · rw [hlaw, hmin]; exact min_le_right _ _
    · have hsc : ∑ z, c z = 2 / Fintype.card κ * mass P := by
        simp only [hc]; rw [← sum_div, ← mul_sum, sum_law]; unfold mass; ring
      have hmass : mass P / 2 ≤ mass P' := by linarith
      have h4 : (2 : ℝ) ^ (-(Real.logb 2 (Fintype.card κ) - 2)) = 4 / Fintype.card κ := by
        rw [neg_sub, Real.rpow_sub (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hκ]
        norm_num
      rw [hsc, h4]
      have := mass_nonneg hP
      calc 2 / (Fintype.card κ : ℝ) * mass P = 4 / Fintype.card κ * (mass P / 2) := by ring
        _ ≤ 4 / Fintype.card κ * mass P' := mul_le_mul_of_nonneg_left hmass (by positivity)

end Prob
