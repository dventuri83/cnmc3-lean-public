/-
# Distance from uniform, conditioned on a random variable

`dev P R Z = (1/2) Σ_{r,z} |Pr[R = r, Z = z] - Pr[Z = z]/|ρ||`, unnormalised: for weights of total
mass one this is `SD((R, Z), (U, Z))`, and `(R ≈_ε U) | Z` of [CL22] reads `dev P R Z ≤ ε`.
Because the weights are not normalised, conditioning on a further variable `W` is additive over
the fibres of `W` (`dev_pair`), which is how the proofs below "fix" random variables.
-/
import Pseudorandom.Prob.Basic

open Finset

namespace Prob

variable {Ω ρ ρ' ζ ζ' γ : Type*} [Fintype Ω]
  [Fintype ρ] [DecidableEq ρ] [Fintype ρ'] [DecidableEq ρ'] [Fintype ζ] [DecidableEq ζ]
  [Fintype ζ'] [DecidableEq ζ'] [Fintype γ] [DecidableEq γ]

/-- `dev P R Z`: the distance of `R` from uniform, conditioned on `Z` (unnormalised). -/
noncomputable def dev (P : Ω → ℝ) (R : Ω → ρ) (Z : Ω → ζ) : ℝ :=
  (1 / 2) * ∑ r, ∑ z, |law P (fun ω => (R ω, Z ω)) (r, z) - law P Z z / Fintype.card ρ|

lemma dev_nonneg (P : Ω → ℝ) (R : Ω → ρ) (Z : Ω → ζ) : 0 ≤ dev P R Z := by
  unfold dev; positivity

lemma sum_unif [Nonempty ρ] (P : Ω → ℝ) (Z : Ω → ζ) :
    ∑ _r : ρ, ∑ z, law P Z z / Fintype.card ρ = mass P := by
  rw [sum_const, card_univ, nsmul_eq_mul, ← sum_div, sum_law]
  have : (0 : ℝ) < Fintype.card ρ := by exact_mod_cast Fintype.card_pos
  field_simp; rfl

lemma sum_law_pair (P : Ω → ℝ) (R : Ω → ρ) (Z : Ω → ζ) :
    ∑ r, ∑ z, law P (fun ω => (R ω, Z ω)) (r, z) = mass P := by
  rw [← Fintype.sum_prod_type' (f := fun r z => law P (fun ω => (R ω, Z ω)) (r, z))]
  exact sum_law P _

lemma dev_le_mass [Nonempty ρ] {P : Ω → ℝ} (hP : ∀ ω, 0 ≤ P ω) (R : Ω → ρ) (Z : Ω → ζ) :
    dev P R Z ≤ mass P := by
  unfold dev
  have : ∑ r, ∑ z, |law P (fun ω => (R ω, Z ω)) (r, z) - law P Z z / Fintype.card ρ| ≤
      ∑ r, ∑ z, (law P (fun ω => (R ω, Z ω)) (r, z) + law P Z z / Fintype.card ρ) := by
    refine sum_le_sum fun r _ => sum_le_sum fun z _ => (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (law_nonneg hP _ _), abs_of_nonneg (div_nonneg (law_nonneg hP _ _)
      (Nat.cast_nonneg _))]
  simp only [sum_add_distrib, sum_law_pair, sum_unif] at this
  linarith

/-- Conditioning on a pair is additive over the fibres of the second component. -/
lemma dev_pair (P : Ω → ℝ) (R : Ω → ρ) (Z : Ω → ζ) (W : Ω → γ) :
    dev P R (fun ω => (Z ω, W ω)) = ∑ w, dev (fib P W w) R Z := by
  unfold dev
  rw [← mul_sum]; congr 1
  have key : ∀ r z w, |law P (fun ω => (R ω, (Z ω, W ω))) (r, (z, w)) -
      law P (fun ω => (Z ω, W ω)) (z, w) / Fintype.card ρ| =
      |law (fib P W w) (fun ω => (R ω, Z ω)) (r, z) - law (fib P W w) Z z / Fintype.card ρ| := by
    intro r z w
    rw [law_fib, law_fib,
      law_congr P (X := fun ω => (R ω, (Z ω, W ω))) (Y := fun ω => ((R ω, Z ω), W ω))
        (a := (r, (z, w))) (b := ((r, z), w)) fun ω => by simp [Prod.ext_iff, and_assoc]]
  simp_rw [Fintype.sum_prod_type, key]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun r _ => ?_
  rw [sum_comm]

lemma sum_sum_ite_eq {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β] (f : α → β)
    (a : α → ℝ) : ∑ b, ∑ x, (if f x = b then a x else 0) = ∑ x, a x := by
  rw [sum_comm]; exact sum_congr rfl fun x _ => by rw [sum_ite_eq]; simp

lemma law_pair_comp (P : Ω → ℝ) (R : Ω → ρ) (Z : Ω → ζ) (f : ζ → ζ') (r : ρ) (z' : ζ') :
    law P (fun ω => (R ω, f (Z ω))) (r, z') =
      ∑ z, if f z = z' then law P (fun ω => (R ω, Z ω)) (r, z) else 0 := by
  unfold law
  rw [show (∑ z, if f z = z' then ∑ ω, (if (R ω, Z ω) = (r, z) then P ω else 0) else 0) =
      ∑ z, ∑ ω, (if f z = z' then (if (R ω, Z ω) = (r, z) then P ω else 0) else 0) from
      sum_congr rfl fun z _ => by split_ifs <;> simp, sum_comm]
  refine sum_congr rfl fun ω _ => ?_
  by_cases h : R ω = r ∧ f (Z ω) = z'
  · rw [sum_eq_single (Z ω)]
    · simp [h.1, h.2]
    · intro z _ hz; simp [Ne.symm hz]
    · simp
  · rw [if_neg (by simpa [Prod.ext_iff] using h)]
    refine (sum_eq_zero fun z _ => ?_).symm
    split_ifs with h1 h2 <;> try rfl
    simp only [Prod.ext_iff] at h2; exact absurd ⟨h2.1, h2.2 ▸ h1⟩ h

lemma law_comp' (P : Ω → ℝ) (Z : Ω → ζ) (f : ζ → ζ') (z' : ζ') :
    law P (fun ω => f (Z ω)) z' = ∑ z, if f z = z' then law P Z z else 0 := law_comp P Z f z'

/-- Forgetting part of the conditioning can only bring `R` closer to uniform. -/
lemma dev_comp_le (P : Ω → ℝ) (R : Ω → ρ) (Z : Ω → ζ) (f : ζ → ζ') :
    dev P R (fun ω => f (Z ω)) ≤ dev P R Z := by
  unfold dev
  gcongr 1 / 2 * ?_
  refine sum_le_sum fun r _ => ?_
  calc _ = ∑ z', |∑ z, if f z = z' then
          (law P (fun ω => (R ω, Z ω)) (r, z) - law P Z z / Fintype.card ρ) else 0| := by
        refine sum_congr rfl fun z' _ => ?_
        rw [law_pair_comp, law_comp', sum_div, ← sum_sub_distrib]
        congr 1; exact sum_congr rfl fun z _ => by split_ifs <;> simp
    _ ≤ ∑ z', ∑ z, if f z = z' then
          |law P (fun ω => (R ω, Z ω)) (r, z) - law P Z z / Fintype.card ρ| else 0 :=
        sum_le_sum fun z' _ => (abs_sum_le_sum_abs _ _).trans
          (sum_le_sum fun z _ => by split_ifs <;> simp)
    _ = _ := sum_sum_ite_eq f _

/-- Conditioning on two variables that determine each other gives the same distance. -/
lemma dev_congr_cond {Z : Ω → ζ} {Z' : Ω → ζ'} (P : Ω → ℝ) (R : Ω → ρ) (f : ζ → ζ') (g : ζ' → ζ)
    (hf : ∀ ω, Z' ω = f (Z ω)) (hg : ∀ ω, Z ω = g (Z' ω)) : dev P R Z' = dev P R Z := by
  have h1 : Z' = fun ω => f (Z ω) := funext hf
  have h2 : Z = fun ω => g (Z' ω) := funext hg
  refine le_antisymm ?_ ?_
  · rw [h1]; exact dev_comp_le P R Z f
  · conv_lhs => rw [h2]
    exact dev_comp_le P R Z' g

/-- A map whose fibres all have the same size keeps the distance from uniform from growing. -/
lemma dev_out_le [Nonempty ρ] (P : Ω → ℝ) (R : Ω → ρ) (Z : Ω → ζ) (g : ρ → ρ')
    (hg : ∀ r', ((univ.filter fun r => g r = r').card : ℝ) * Fintype.card ρ' = Fintype.card ρ) :
    dev P (fun ω => g (R ω)) Z ≤ dev P R Z := by
  unfold dev
  gcongr 1 / 2 * ?_
  rw [sum_comm, sum_comm (s := (univ : Finset ρ))]
  refine sum_le_sum fun z _ => ?_
  calc _ = ∑ r', |∑ r, if g r = r' then
          (law P (fun ω => (R ω, Z ω)) (r, z) - law P Z z / Fintype.card ρ) else 0| := by
        refine sum_congr rfl fun r' _ => ?_
        have e1 : law P (fun ω => (g (R ω), Z ω)) (r', z) =
            ∑ r, if g r = r' then law P (fun ω => (R ω, Z ω)) (r, z) else 0 := by
          rw [law_congr P (X := fun ω => (g (R ω), Z ω)) (Y := fun ω => (Z ω, g (R ω)))
            (a := (r', z)) (b := (z, r')) fun ω => by simp [Prod.ext_iff, and_comm],
            law_pair_comp]
          exact sum_congr rfl fun r _ => by
            rw [law_congr P (X := fun ω => (Z ω, R ω)) (Y := fun ω => (R ω, Z ω))
              (a := (z, r)) (b := (r, z)) fun ω => by simp [Prod.ext_iff, and_comm]]
        have e2 : law P Z z / Fintype.card ρ' =
            ∑ r, if g r = r' then law P Z z / Fintype.card ρ else 0 := by
          rw [← sum_filter, sum_const, nsmul_eq_mul]
          haveI : Nonempty ρ' := ⟨r'⟩
          have hρ' : (0 : ℝ) < Fintype.card ρ' := by exact_mod_cast Fintype.card_pos
          have hρ : (0 : ℝ) < Fintype.card ρ := by exact_mod_cast Fintype.card_pos
          have := hg r'
          have hf : ((univ.filter fun r => g r = r').card : ℝ) ≠ 0 := by
            intro h0; rw [h0, zero_mul] at this; linarith
          rw [← this]; field_simp
        rw [e1, e2, ← sum_sub_distrib]
        congr 1; exact sum_congr rfl fun r _ => by split_ifs <;> simp
    _ ≤ ∑ r', ∑ r, if g r = r' then
          |law P (fun ω => (R ω, Z ω)) (r, z) - law P Z z / Fintype.card ρ| else 0 :=
        sum_le_sum fun r' _ => (abs_sum_le_sum_abs _ _).trans
          (sum_le_sum fun r _ => by split_ifs <;> simp)
    _ = _ := sum_sum_ite_eq g _

end Prob
