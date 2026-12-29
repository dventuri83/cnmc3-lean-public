/-
# Worst-case conditional min-entropy and splitting the weights

For the assembly of [Li23, Lemma 5.1] the weights are split into finitely many parts
(`P·h(A, Z)`, one for each row chosen by the somewhere condensers). Average conditional
min-entropy does not pass to such parts, worst-case conditional min-entropy does:

* `WME P Y Z k`: `Pr[Y = y, Z = z] ≤ 2^{-k} Pr[Z = z]` for all `y, z`;
* `wme_mul`: multiplying the weights by a function of the other side and of `Z` keeps it;
* `wme_other`: fixing a function of the other side keeps it;
* `wme_fix`: [Li23, Lemma 2.24] in worst-case form: fixing `F` with `|range F| ≤ 2^l` costs
  `l + s` bits, after removing fibres of total mass at most `2^{-s}`;
* `dev_add`: the distance from uniform is subadditive in the weights.
-/
import Pseudorandom.CB.Round
import Pseudorandom.Condenser.Step

open Finset

namespace Prob

variable {Ω α β ζ φ γ ρ : Type} [Fintype Ω] [Fintype α] [DecidableEq α] [Fintype β]
  [DecidableEq β] [Fintype ζ] [DecidableEq ζ] [Fintype φ] [DecidableEq φ] [Fintype γ]
  [DecidableEq γ] [Fintype ρ] [DecidableEq ρ]

/-- Worst-case conditional min-entropy: `Pr[Y = y | Z = z] ≤ 2^{-k}` for every `z`. -/
def WME (P : Ω → ℝ) (Y : Ω → γ) (Z : Ω → ζ) (k : ℝ) : Prop :=
  ∀ y z, law P (fun ω => (Y ω, Z ω)) (y, z) ≤ (2 : ℝ) ^ (-k) * law P Z z

lemma wme_cme {P : Ω → ℝ} {Y : Ω → γ} {Z : Ω → ζ} {k : ℝ} (h : WME P Y Z k) :
    CondMinEnt P Y Z k :=
  ⟨fun z => (2 : ℝ) ^ (-k) * law P Z z, fun y z => h y z, by rw [← mul_sum, sum_law]; rfl⟩

lemma wme_mono {P : Ω → ℝ} {Y : Ω → γ} {Z : Ω → ζ} {k k' : ℝ} (hP : ∀ ω, 0 ≤ P ω)
    (hk : k' ≤ k) (h : WME P Y Z k) : WME P Y Z k' := fun y z =>
  (h y z).trans (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)) (law_nonneg hP Z z))

/-- `Σ_ω Q(ω) h(X ω) [Y ω = y] · mass Q = (Σ_ω Q(ω) h(X ω)) · Pr[Y = y]` for independent `X, Y`. -/
lemma law_mul_indep {Q : Ω → ℝ} {X : Ω → α} {Y : Ω → β} (hI : Indep Q X Y) (h : α → ℝ) (y : β) :
    law (fun ω => Q ω * h (X ω)) Y y * mass Q = (∑ ω, Q ω * h (X ω)) * law Q Y y := by
  have e1 : law (fun ω => Q ω * h (X ω)) Y y =
      ∑ p : α × β, (h p.1 * if p.2 = y then 1 else 0) * law Q (fun ω => (X ω, Y ω)) p := by
    rw [sum_law_mul Q (fun ω => (X ω, Y ω))]
    unfold law; refine sum_congr rfl fun ω _ => ?_
    split_ifs <;> ring
  have e2 : ∑ ω, Q ω * h (X ω) = ∑ x, h x * law Q X x := by
    rw [sum_law_mul Q X]; exact sum_congr rfl fun ω _ => by ring
  rw [e1, e2, Fintype.sum_prod_type, sum_mul, sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_eq_single y (fun b _ hb => by simp [hb]) (by simp)]
  simp only [if_true, mul_one]
  rw [mul_assoc, hI x y]; ring

/-- In the fibre `Z = z`, a variable of the form `g(B, Z)` is a function of `B`. -/
lemma law_side_fib (P : Ω → ℝ) {B : Ω → β} {Z : Ω → ζ} (g : β → ζ → γ) (y : γ) (z : ζ) :
    law P (fun ω => (g (B ω) (Z ω), Z ω)) (y, z) = law (fib P Z z) (fun ω => g (B ω) z) y := by
  rw [law_fib]; unfold law
  exact sum_congr rfl fun ω _ => by
    by_cases h : Z ω = z
    · simp [h]
    · simp [h]

/-- Reweighting by a function of the other side and of `Z` keeps worst-case min-entropy. -/
lemma wme_mul {P : Ω → ℝ} (hP : ∀ ω, 0 ≤ P ω) {A : Ω → α} {Z : Ω → ζ} {B : Ω → β}
    (hM : Markov P A Z B) (g : β → ζ → γ) (h : α → ζ → ℝ) (hh : ∀ a z, 0 ≤ h a z) {k : ℝ}
    (hW : WME P (fun ω => g (B ω) (Z ω)) Z k) :
    WME (fun ω => P ω * h (A ω) (Z ω)) (fun ω => g (B ω) (Z ω)) Z k := by
  intro y z
  set Q := fib P Z z
  have hQ : ∀ ω, 0 ≤ Q ω := fib_nonneg hP Z z
  have hI : Indep Q A (fun ω => g (B ω) z) := indep_comp id (fun b => g b z) (hM z)
  have eQ : fib (fun ω => P ω * h (A ω) (Z ω)) Z z = fun ω => Q ω * h (A ω) z := by
    funext ω; simp only [Q, fib]; split_ifs with hz
    · rw [hz]
    · simp
  rw [law_side_fib, eQ, show law (fun ω => P ω * h (A ω) (Z ω)) Z z =
    mass (fun ω => Q ω * h (A ω) z) by rw [← eQ, mass_fib]]
  have hW' := hW y z
  rw [law_side_fib, show law P Z z = mass Q from (mass_fib P Z z).symm] at hW'
  have key := law_mul_indep hI (fun a => h a z) y
  set H := ∑ ω, Q ω * h (A ω) z
  have hH : 0 ≤ H := sum_nonneg fun ω _ => mul_nonneg (hQ ω) (hh _ _)
  have hmass : mass (fun ω => Q ω * h (A ω) z) = H := rfl
  rw [hmass]
  rcases (mass_nonneg hQ).lt_or_eq with hm | hm
  · have : law (fun ω => Q ω * h (A ω) z) (fun ω => g (B ω) z) y =
        H * law Q (fun ω => g (B ω) z) y / mass Q := by
      rw [eq_div_iff hm.ne']; exact key
    rw [this, div_le_iff₀ hm]
    calc H * law Q (fun ω => g (B ω) z) y ≤ H * ((2 : ℝ) ^ (-k) * mass Q) :=
          mul_le_mul_of_nonneg_left hW' hH
      _ = _ := by ring
  · have h0 : ∀ ω, Q ω = 0 := eq_zero_of_mass_zero hQ hm.symm
    have : law (fun ω => Q ω * h (A ω) z) (fun ω => g (B ω) z) y = 0 :=
      sum_eq_zero fun ω _ => by simp [h0 ω]
    rw [this]; positivity

/-- Fixing a function of the other side keeps worst-case min-entropy. -/
lemma wme_other {P : Ω → ℝ} (hP : ∀ ω, 0 ≤ P ω) {A : Ω → α} {Z : Ω → ζ} {B : Ω → β}
    (hM : Markov P A Z B) (g : β → ζ → γ) (f : α → ζ → φ) {k : ℝ}
    (hW : WME P (fun ω => g (B ω) (Z ω)) Z k) :
    WME P (fun ω => g (B ω) (Z ω)) (fun ω => (Z ω, f (A ω) (Z ω))) k := by
  rintro y ⟨z, v⟩
  -- the fibre `(z, v)` is the fibre `z` reweighted by `1[f(A, z) = v]`
  have e1 : law P (fun ω => (g (B ω) (Z ω), (Z ω, f (A ω) (Z ω)))) (y, (z, v)) =
      law (fun ω => P ω * (fun a z' => if f a z' = v then (1 : ℝ) else 0) (A ω) (Z ω))
        (fun ω => (g (B ω) (Z ω), Z ω)) (y, z) := by
    unfold law; refine sum_congr rfl fun ω _ => ?_
    by_cases h1 : Z ω = z <;> by_cases h2 : g (B ω) (Z ω) = y <;>
      by_cases h3 : f (A ω) (Z ω) = v <;> simp_all
  have e2 : law P (fun ω => (Z ω, f (A ω) (Z ω))) (z, v) =
      law (fun ω => P ω * (fun a z' => if f a z' = v then (1 : ℝ) else 0) (A ω) (Z ω)) Z z := by
    unfold law; refine sum_congr rfl fun ω _ => ?_
    by_cases h1 : Z ω = z <;> by_cases h3 : f (A ω) (Z ω) = v <;> simp [h1, h3]
  rw [e1, e2]
  exact wme_mul hP hM g (fun a z' => if f a z' = v then (1 : ℝ) else 0)
    (fun a z' => by split_ifs <;> norm_num) hW y z

/-- **[Li23, Lemma 2.24], worst-case form.** Fixing `F` with at most `2^l` values: after removing
the fibres `(z, f)` of mass below `2^{-(l+s)} Pr[Z = z]` (total mass at most `2^{-s}`), the
min-entropy drops by at most `l + s`. The removal multiplies the weights by an indicator of
`(Z, F)`. -/
lemma wme_fix {P : Ω → ℝ} (hP : ∀ ω, 0 ≤ P ω) {Y : Ω → γ} {Z : Ω → ζ} (F : Ω → φ) {k l s : ℝ}
    (hc : (Fintype.card φ : ℝ) ≤ (2 : ℝ) ^ l) (hW : WME P Y Z k) :
    ∃ G : ζ × φ → ℝ, (∀ c, G c = 0 ∨ G c = 1) ∧
      mass P - mass (fun ω => P ω * G (Z ω, F ω)) ≤ (2 : ℝ) ^ (-s) * mass P ∧
      WME (fun ω => P ω * G (Z ω, F ω)) Y (fun ω => (Z ω, F ω)) (k - l - s) := by
  classical
  set G : ζ × φ → ℝ := fun c =>
    if (2 : ℝ) ^ (-(l + s)) * law P Z c.1 ≤ law P (fun ω => (Z ω, F ω)) c then 1 else 0 with hG
  have hG01 : ∀ c, G c = 0 ∨ G c = 1 := fun c => by simp only [hG]; split_ifs <;> simp
  have hG0 : ∀ c, 0 ≤ G c := fun c => by rcases hG01 c with h | h <;> rw [h] <;> norm_num
  set P'' : Ω → ℝ := fun ω => P ω * G (Z ω, F ω)
  have hlawP'' : ∀ c, law P'' (fun ω => (Z ω, F ω)) c = law P (fun ω => (Z ω, F ω)) c * G c := by
    intro c; unfold law; rw [sum_mul]; refine sum_congr rfl fun ω _ => ?_
    by_cases h : (Z ω, F ω) = c
    · rw [if_pos h, if_pos h]; simp only [P'']; rw [h]
    · simp [h]
  refine ⟨G, hG01, ?_, ?_⟩
  · -- the removed mass
    have e : mass P - mass P'' = ∑ c : ζ × φ, law P (fun ω => (Z ω, F ω)) c * (1 - G c) := by
      have h1 : mass P = ∑ c, law P (fun ω => (Z ω, F ω)) c := (sum_law _ _).symm
      have h2 : mass P'' = ∑ c, law P (fun ω => (Z ω, F ω)) c * G c := by
        unfold mass; rw [← sum_law P'' (fun ω => (Z ω, F ω))]
        exact sum_congr rfl fun c _ => hlawP'' c
      rw [h1, h2, ← sum_sub_distrib]; exact sum_congr rfl fun c _ => by ring
    rw [e, Fintype.sum_prod_type]
    have hz : ∀ z, ∑ f, law P (fun ω => (Z ω, F ω)) (z, f) * (1 - G (z, f)) ≤
        (2 : ℝ) ^ (-s) * law P Z z := by
      intro z
      calc ∑ f, law P (fun ω => (Z ω, F ω)) (z, f) * (1 - G (z, f))
          ≤ ∑ _f : φ, (2 : ℝ) ^ (-(l + s)) * law P Z z := by
            refine sum_le_sum fun f _ => ?_
            simp only [hG]; split_ifs with h
            · simp only [sub_self, mul_zero]
              exact mul_nonneg (by positivity) (law_nonneg hP Z z)
            · push_neg at h; linarith
        _ = (Fintype.card φ : ℝ) * ((2 : ℝ) ^ (-(l + s)) * law P Z z) := by
            rw [sum_const, card_univ, nsmul_eq_mul]
        _ ≤ (2 : ℝ) ^ l * ((2 : ℝ) ^ (-(l + s)) * law P Z z) :=
            mul_le_mul_of_nonneg_right hc (mul_nonneg (by positivity) (law_nonneg hP Z z))
        _ = (2 : ℝ) ^ (-s) * law P Z z := by
            rw [← mul_assoc, ← Real.rpow_add (by norm_num)]; ring_nf
    calc ∑ z, ∑ f, law P (fun ω => (Z ω, F ω)) (z, f) * (1 - G (z, f))
        ≤ ∑ z, (2 : ℝ) ^ (-s) * law P Z z := sum_le_sum fun z _ => hz z
      _ = _ := by rw [← mul_sum, sum_law]; rfl
  · -- the min-entropy on the kept fibres
    rintro y ⟨z, f⟩
    have e1 : law P'' (fun ω => (Y ω, (Z ω, F ω))) (y, (z, f)) =
        law P (fun ω => (Y ω, (Z ω, F ω))) (y, (z, f)) * G (z, f) := by
      unfold law; rw [sum_mul]; refine sum_congr rfl fun ω _ => ?_
      by_cases h : (Y ω, (Z ω, F ω)) = (y, (z, f))
      · rw [if_pos h, if_pos h]; simp only [P'']
        simp only [Prod.mk.injEq] at h; rw [h.2.1, h.2.2]
      · simp [h]
    rw [e1, hlawP'']
    simp only [hG]
    split_ifs with h
    · rw [mul_one, mul_one]
      have h1 : law P (fun ω => (Y ω, (Z ω, F ω))) (y, (z, f)) ≤
          law P (fun ω => (Y ω, Z ω)) (y, z) := by
        unfold law; exact sum_le_sum fun ω _ => by
          by_cases h2 : Y ω = y ∧ Z ω = z ∧ F ω = f
          · simp [h2.1, h2.2.1, h2.2.2]
          · simp only [Prod.mk.injEq]; rw [if_neg h2]; split_ifs <;> simp [hP ω]
      refine h1.trans ((hW y z).trans ?_)
      have e2 : (2 : ℝ) ^ (-k) = (2 : ℝ) ^ (-(k - l - s)) * (2 : ℝ) ^ (-(l + s)) := by
        rw [← Real.rpow_add (by norm_num)]; ring_nf
      rw [e2, mul_assoc]
      exact mul_le_mul_of_nonneg_left h (by positivity)
    · simp

/-! ### Subadditivity of the distance -/

lemma law_add (P Q : Ω → ℝ) (X : Ω → γ) (x : γ) :
    law (fun ω => P ω + Q ω) X x = law P X x + law Q X x := by
  unfold law; rw [← sum_add_distrib]; exact sum_congr rfl fun ω _ => by split_ifs <;> simp

lemma dev_add (P Q : Ω → ℝ) (R : Ω → ρ) (Z : Ω → ζ) :
    dev (fun ω => P ω + Q ω) R Z ≤ dev P R Z + dev Q R Z := by
  unfold dev
  rw [← mul_add, ← sum_add_distrib]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun r _ => ?_) (by norm_num)
  rw [← sum_add_distrib]
  refine sum_le_sum fun z _ => ?_
  rw [law_add, law_add]
  calc |law P (fun ω => (R ω, Z ω)) (r, z) + law Q (fun ω => (R ω, Z ω)) (r, z) -
        (law P Z z + law Q Z z) / Fintype.card ρ|
      = |(law P (fun ω => (R ω, Z ω)) (r, z) - law P Z z / Fintype.card ρ) +
          (law Q (fun ω => (R ω, Z ω)) (r, z) - law Q Z z / Fintype.card ρ)| := by ring_nf
    _ ≤ _ := abs_add_le _ _

lemma dev_sum {ι : Type} (s : Finset ι) (P : ι → Ω → ℝ) (R : Ω → ρ) (Z : Ω → ζ) :
    dev (fun ω => ∑ i ∈ s, P i ω) R Z ≤ ∑ i ∈ s, dev (P i) R Z := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have : dev (fun _ : Ω => (0 : ℝ)) R Z = 0 := by unfold dev law; simp
    simpa using this.le
  | insert a s ha ih =>
    simp only [sum_insert ha]
    exact (dev_add (P a) (fun ω => ∑ i ∈ s, P i ω) R Z).trans (add_le_add le_rfl ih)

end Prob
