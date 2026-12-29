/-
# Independence and Markov chains

* `Indep P X Y`: `X` and `Y` are independent (unnormalised: `Pr[X=x,Y=y]·mass = Pr[X=x]·Pr[Y=y]`);
* `Markov P X Z Y`: `X ↔ Z ↔ Y` [CL22, Def. 3.24], i.e. independence on every fibre of `Z`.
* `markov_fn_left`, `markov_fix_left` = [CL22, Lemma 3.25]; `minEnt_fib_indep`,
  `condMinEnt_markov`: fixing a variable independent of `X` keeps the min-entropy of `X`.
-/
import Pseudorandom.Prob.MinEnt

open Finset

namespace Prob

variable {Ω α β α' β' ζ γ : Type*} [Fintype Ω] [Fintype α] [DecidableEq α] [Fintype β]
  [DecidableEq β] [Fintype α'] [DecidableEq α'] [Fintype β'] [DecidableEq β'] [Fintype ζ]
  [DecidableEq ζ] [Fintype γ] [DecidableEq γ]

/-- `X` and `Y` are independent, unnormalised. -/
def Indep (P : Ω → ℝ) (X : Ω → α) (Y : Ω → β) : Prop :=
  ∀ x y, law P (fun ω => (X ω, Y ω)) (x, y) * mass P = law P X x * law P Y y

/-- `X ↔ Z ↔ Y` is a Markov chain. -/
def Markov (P : Ω → ℝ) (X : Ω → α) (Z : Ω → ζ) (Y : Ω → β) : Prop :=
  ∀ z, Indep (fib P Z z) X Y

lemma eq_zero_of_mass_zero {P : Ω → ℝ} (hP : ∀ ω, 0 ≤ P ω) (h : mass P = 0) (ω : Ω) : P ω = 0 :=
  (sum_eq_zero_iff_of_nonneg fun ω _ => hP ω).1 h ω (mem_univ ω)

lemma law_eq_zero_of_mass_zero {P : Ω → ℝ} (hP : ∀ ω, 0 ≤ P ω) (h : mass P = 0) (X : Ω → α)
    (x : α) : law P X x = 0 :=
  sum_eq_zero fun ω _ => by simp [eq_zero_of_mass_zero hP h ω]

/-- Laws only see the points of positive weight. -/
lemma law_congr_ae {P : Ω → ℝ} {X Y : Ω → α} (h : ∀ ω, P ω ≠ 0 → X ω = Y ω) (x : α) :
    law P X x = law P Y x := by
  unfold law
  exact sum_congr rfl fun ω _ => by
    by_cases hω : P ω = 0
    · simp [hω]
    · rw [h ω hω]

lemma indep_congr_ae {P : Ω → ℝ} {X X' : Ω → α} {Y Y' : Ω → β} (hX : ∀ ω, P ω ≠ 0 → X ω = X' ω)
    (hY : ∀ ω, P ω ≠ 0 → Y ω = Y' ω) (h : Indep P X Y) : Indep P X' Y' := by
  intro x y
  rw [← law_congr_ae hX, ← law_congr_ae hY,
    ← law_congr_ae (X := fun ω => (X ω, Y ω)) fun ω hω => by rw [hX ω hω, hY ω hω]]
  exact h x y

lemma indep_symm {P : Ω → ℝ} {X : Ω → α} {Y : Ω → β} (h : Indep P X Y) : Indep P Y X := by
  intro y x
  rw [law_congr P (Y := fun ω => (X ω, Y ω)) (b := (x, y))
    fun ω => by simp [Prod.ext_iff, and_comm], h x y, mul_comm]

lemma law_pair_map (P : Ω → ℝ) (X : Ω → α) (Y : Ω → β) (f : α → α') (g : β → β') (a : α')
    (b : β') : law P (fun ω => (f (X ω), g (Y ω))) (a, b) =
      ∑ x, ∑ y, if f x = a ∧ g y = b then law P (fun ω => (X ω, Y ω)) (x, y) else 0 := by
  rw [law_comp P (fun ω => (X ω, Y ω)) (fun p => (f p.1, g p.2)) (a, b), Fintype.sum_prod_type]
  simp only [Prod.ext_iff]

/-- Functions of independent variables are independent. -/
lemma indep_comp {P : Ω → ℝ} {X : Ω → α} {Y : Ω → β} (f : α → α') (g : β → β')
    (h : Indep P X Y) : Indep P (fun ω => f (X ω)) (fun ω => g (Y ω)) := by
  intro a b
  rw [law_pair_map, law_comp, law_comp, sum_mul, sum_mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_mul]
  refine sum_congr rfl fun y _ => ?_
  by_cases h1 : f x = a <;> by_cases h2 : g y = b <;> simp [h1, h2, h x y]

lemma law_fib_fn_pair (Q : Ω → ℝ) (X : Ω → α) (Y : Ω → β) (g : α → γ) (w : γ) (x : α) (y : β) :
    law (fib Q (fun ω => g (X ω)) w) (fun ω => (X ω, Y ω)) (x, y) =
      if g x = w then law Q (fun ω => (X ω, Y ω)) (x, y) else 0 := by
  unfold law fib
  split_ifs with hg
  · exact sum_congr rfl fun ω _ => by
      by_cases h : X ω = x ∧ Y ω = y
      · simp [h.1, h.2, hg]
      · simp only [Prod.ext_iff]; rw [if_neg h, if_neg h]
  · exact sum_eq_zero fun ω _ => by
      by_cases h : X ω = x ∧ Y ω = y
      · simp [h.1, h.2, hg]
      · simp only [Prod.ext_iff]; rw [if_neg h]

lemma law_fib_fn (Q : Ω → ℝ) (X : Ω → α) (g : α → γ) (w : γ) (x : α) :
    law (fib Q (fun ω => g (X ω)) w) X x = if g x = w then law Q X x else 0 := by
  unfold law fib
  split_ifs with hg
  · exact sum_congr rfl fun ω _ => by by_cases h : X ω = x <;> simp [h, hg]
  · exact sum_eq_zero fun ω _ => by by_cases h : X ω = x <;> simp [h, hg]

/-- Fixing a function of `X` keeps `X` independent of `Y`. -/
lemma indep_fib_left {Q : Ω → ℝ} (hQ : ∀ ω, 0 ≤ Q ω) {X : Ω → α} {Y : Ω → β} (g : α → γ)
    (w : γ) (h : Indep Q X Y) : Indep (fib Q (fun ω => g (X ω)) w) X Y := by
  intro x y
  have e3 : law (fib Q (fun ω => g (X ω)) w) Y y =
      ∑ x', if g x' = w then law Q (fun ω => (X ω, Y ω)) (x', y) else 0 := by
    rw [← law_snd (fib Q (fun ω => g (X ω)) w) X Y y]; exact sum_congr rfl fun x' _ => law_fib_fn_pair Q X Y g w x' y
  have e4 : mass (fib Q (fun ω => g (X ω)) w) = ∑ x', if g x' = w then law Q X x' else 0 := by
    unfold mass; rw [← sum_law _ X]; exact sum_congr rfl fun x' _ => law_fib_fn Q X g w x'
  rw [law_fib_fn_pair, law_fib_fn, e3, e4]
  by_cases hM : mass Q = 0
  · simp [law_eq_zero_of_mass_zero hQ hM]
  · refine mul_right_cancel₀ hM ?_
    split_ifs with hg
    · rw [mul_assoc, mul_comm (∑ x', _), ← mul_assoc, h x y, mul_assoc, mul_assoc]
      congr 1
      rw [sum_mul, mul_sum]
      refine sum_congr rfl fun x' _ => ?_
      split_ifs
      · rw [h x' y]; ring
      · simp
    · simp

lemma indep_fib_right {Q : Ω → ℝ} (hQ : ∀ ω, 0 ≤ Q ω) {X : Ω → α} {Y : Ω → β} (g : β → γ)
    (w : γ) (h : Indep Q X Y) : Indep (fib Q (fun ω => g (Y ω)) w) X Y :=
  indep_symm (indep_fib_left hQ g w (indep_symm h))

/-- [CL22, Lemma 3.25], first item: if `W = f(X, Z)` then `(X, W) ↔ Z ↔ Y`. -/
lemma markov_fn_left {P : Ω → ℝ} {X : Ω → α} {Z : Ω → ζ} {Y : Ω → β} (f : α → ζ → γ)
    (h : Markov P X Z Y) : Markov P (fun ω => (X ω, f (X ω) (Z ω))) Z Y := by
  intro z
  refine indep_congr_ae (X := fun ω => (fun x => (x, f x z)) (X ω)) (fun ω hω => ?_)
    (fun _ _ => rfl) (indep_comp (fun x => (x, f x z)) id (h z))
  unfold fib at hω; split_ifs at hω with hz
  · simp [hz]
  · exact absurd rfl hω

/-- [CL22, Lemma 3.25], second item: if `W = f(X, Z)` then `X ↔ (Z, W) ↔ Y` ("fix `W`"). -/
lemma markov_fix_left {P : Ω → ℝ} (hP : ∀ ω, 0 ≤ P ω) {X : Ω → α} {Z : Ω → ζ} {Y : Ω → β}
    (f : α → ζ → γ) (h : Markov P X Z Y) :
    Markov P X (fun ω => (Z ω, f (X ω) (Z ω))) Y := by
  rintro ⟨z, w⟩
  rw [← fib_fib]
  have e : fib (fib P Z z) (fun ω => f (X ω) (Z ω)) w = fib (fib P Z z) (fun ω => f (X ω) z) w := by
    funext ω; unfold fib; by_cases hz : Z ω = z <;> simp [hz]
  rw [e]
  exact indep_fib_left (fib_nonneg hP Z z) (fun x => f x z) w (h z)

lemma markov_symm {P : Ω → ℝ} {X : Ω → α} {Z : Ω → ζ} {Y : Ω → β} (h : Markov P X Z Y) :
    Markov P Y Z X := fun z => indep_symm (h z)

lemma markov_fn_right {P : Ω → ℝ} {X : Ω → α} {Z : Ω → ζ} {Y : Ω → β} (f : β → ζ → γ)
    (h : Markov P X Z Y) : Markov P X Z (fun ω => (Y ω, f (Y ω) (Z ω))) :=
  markov_symm (markov_fn_left f (markov_symm h))

lemma markov_fix_right {P : Ω → ℝ} (hP : ∀ ω, 0 ≤ P ω) {X : Ω → α} {Z : Ω → ζ} {Y : Ω → β}
    (f : β → ζ → γ) (h : Markov P X Z Y) : Markov P X (fun ω => (Z ω, f (Y ω) (Z ω))) Y :=
  markov_symm (markov_fix_left hP f (markov_symm h))

/-- Fixing a variable independent of `X` keeps the min-entropy of `X`. -/
lemma minEnt_fib_indep {P : Ω → ℝ} (hP : ∀ ω, 0 ≤ P ω) {X : Ω → α} {Y : Ω → β} {k : ℝ}
    (hI : Indep P X Y) (h : MinEnt P X k) (y : β) : MinEnt (fib P Y y) X k := by
  intro x
  rw [mass_fib, law_fib]
  by_cases hM : mass P = 0
  · rw [law_eq_zero_of_mass_zero hP hM, law_eq_zero_of_mass_zero hP hM]; simp
  · have hM0 : 0 < mass P := lt_of_le_of_ne (mass_nonneg hP) (Ne.symm hM)
    have h1 := hI x y
    have h2 := h x
    have h3 := law_nonneg hP Y y
    have : law P (fun ω => (X ω, Y ω)) (x, y) * mass P ≤ (2 : ℝ) ^ (-k) * law P Y y * mass P := by
      rw [h1]; nlinarith
    exact le_of_mul_le_mul_right this hM0

end Prob
