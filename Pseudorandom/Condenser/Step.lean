/-
# The one-bit somewhere condenser of [Zuckerman07, Thm. 8.3], conditional and unnormalised

An edge `(a, b, c)` of the point-line incidence graph over `𝔽_p` has the endpoints
`pt = (b, ab + c)` and `ln = (a, c)` (the point lies on the line `y = ax + c`). If the edge has
min-entropy `k` given `Z`, then, outside a set of small mass, one of the two endpoints is light
(probability at most `w(z)/n` in the fibre `Z = z`). The proof is the paper's: the heavy points
and heavy lines form sets of size at most `n`, and the edges between them are incidences, which the
incidence theorem (`ST_prime_field`, ported from lean-bourgain) bounds by `C n^{3/2 - η}`.

Differences from the paper: conditional form with an arbitrary reference `w` on the fibres (the
paper has no conditioning), and the light/heavy split is returned as the selector `condSel`
instead of a statement on convex combinations ([Zuckerman07, Lemma 8.5] is not needed).
-/
import Pseudorandom.Incidence.Incidence
import Pseudorandom.Prob.MinEnt

open Finset

namespace Prob

variable {Ω ζ : Type} [Fintype Ω] [Fintype ζ] [DecidableEq ζ] (p : ℕ)

/-- The point endpoint `(b, ab + c)` of the edge `(a, b, c)`. -/
def ptOf (e : ZMod p × ZMod p × ZMod p) : ZMod p × ZMod p := (e.2.1, e.1 * e.2.1 + e.2.2)

/-- The line endpoint `(a, c)` (the line `y = ax + c`) of the edge `(a, b, c)`. -/
def lnOf (e : ZMod p × ZMod p × ZMod p) : ZMod p × ZMod p := (e.1, e.2.2)

lemma sum_law_mul {α : Type} [Fintype α] [DecidableEq α] (P : Ω → ℝ) (X : Ω → α) (g : α → ℝ) :
    ∑ a, g a * law P X a = ∑ ω, g (X ω) * P ω := by
  unfold law
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun ω _ => ?_
  rw [sum_eq_single (X ω)] <;> simp_all

lemma law_fib_le {α γ : Type} [Fintype α] [DecidableEq α] [DecidableEq γ] {Q : Ω → ℝ}
    (hQ : ∀ ω, 0 ≤ Q ω) (G : Ω → γ) (j : γ) (X : Ω → α) (a : α) :
    law (fib Q G j) X a ≤ law Q X a :=
  sum_le_sum fun ω _ => by unfold fib; split_ifs <;> simp [hQ ω]

variable {p}

open Classical in
/-- The heavy-point test in the fibre `Z = z`. -/
noncomputable def heavyPt (n : ℕ) (Q : Ω → ℝ) (E : Ω → ZMod p × ZMod p × ZMod p) (Z : Ω → ζ)
    (w : ζ → ℝ) (z : ζ) (x : ZMod p × ZMod p) : Bool :=
  decide (w z < n * law Q (fun ω => (ptOf p (E ω), Z ω)) (x, z))

open Classical in
/-- The heavy-line test in the fibre `Z = z`. -/
noncomputable def heavyLn (n : ℕ) (Q : Ω → ℝ) (E : Ω → ZMod p × ZMod p × ZMod p) (Z : Ω → ζ)
    (w : ζ → ℝ) (z : ζ) (x : ZMod p × ZMod p) : Bool :=
  decide (w z < n * law Q (fun ω => (lnOf p (E ω), Z ω)) (x, z))

/-- The selector: `0` if the point is light, else `1` if the line is light, else `2` (bad). -/
noncomputable def condSel (n : ℕ) (Q : Ω → ℝ) (E : Ω → ZMod p × ZMod p × ZMod p) (Z : Ω → ζ)
    (w : ζ → ℝ) (e : ZMod p × ZMod p × ZMod p) (z : ζ) : Fin 3 :=
  if heavyPt n Q E Z w z (ptOf p e) = false then 0
  else if heavyLn n Q E Z w z (lnOf p e) = false then 1 else 2

/-- The number of heavy elements in a fibre is at most `n`. -/
lemma card_heavy_le {α : Type} [Fintype α] [DecidableEq α] {n : ℕ} {Q : Ω → ℝ}
    (hQ : ∀ ω, 0 ≤ Q ω) (X : Ω → α) (Z : Ω → ζ) {w : ζ → ℝ} (z : ζ)
    (hw : law Q Z z ≤ w z) :
    ((univ.filter fun x => w z < n * law Q (fun ω => (X ω, Z ω)) (x, z)).card : ℝ) ≤ n := by
  set S := univ.filter fun x => w z < n * law Q (fun ω => (X ω, Z ω)) (x, z)
  have hsum : ∑ x ∈ S, law Q (fun ω => (X ω, Z ω)) (x, z) ≤ w z := by
    refine le_trans ?_ ((law_snd Q X Z z).le.trans hw)
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ => law_nonneg hQ _ _
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rcases S.eq_empty_or_nonempty with h | h
  · rw [h]; simp
  have hw0 : 0 < w z := by
    obtain ⟨x, hx⟩ := h
    have h1 := (mem_filter.1 hx).2
    have h2 : law Q (fun ω => (X ω, Z ω)) (x, z) ≤ w z :=
      (single_le_sum (f := fun x => law Q (fun ω => (X ω, Z ω)) (x, z))
        (fun x _ => law_nonneg hQ _ _) hx).trans hsum
    rcases hn.lt_or_eq with hn' | hn'
    · by_contra hc; push_neg at hc
      nlinarith [law_nonneg hQ (fun ω => (X ω, Z ω)) (x, z)]
    · rw [← hn'] at h1; simp at h1
      linarith [law_nonneg hQ (fun ω => (X ω, Z ω)) (x, z)]
  have : (S.card : ℝ) * w z ≤ n * w z := by
    calc (S.card : ℝ) * w z = ∑ x ∈ S, w z := by simp
      _ ≤ ∑ x ∈ S, n * law Q (fun ω => (X ω, Z ω)) (x, z) :=
          sum_le_sum fun x hx => (mem_filter.1 hx).2.le
      _ = n * ∑ x ∈ S, law Q (fun ω => (X ω, Z ω)) (x, z) := by rw [mul_sum]
      _ ≤ n * w z := mul_le_mul_of_nonneg_left hsum hn
  exact le_of_mul_le_mul_right this hw0

/-- **[Zuckerman07, Thm. 8.3], conditional.** Let `w` bound the mass of each fibre of `Z`, and let
the edge `E` have probability at most `2^{-k} w(z)` in the fibre `z`. With the selector
`J = condSel n Q E Z w (E, Z)`: on `J = 0` the point has probability at most `w(z)/n`, on `J = 1`
the line has probability at most `w(z)/n`, and `J = 2` has mass at most
`C n^{3/2-η} 2^{-k} Σ_z w(z)`, for `p^β ≤ n ≤ p^{2-β}`. -/
theorem cond_step [Fact p.Prime] (β : ℝ) (hβ : 0 < β) (n : ℕ+) (hn1 : (p : ℝ) ^ β ≤ n)
    (hn2 : (n : ℝ) ≤ (p : ℝ) ^ (2 - β)) {Q : Ω → ℝ} (hQ : ∀ ω, 0 ≤ Q ω)
    (E : Ω → ZMod p × ZMod p × ZMod p) (Z : Ω → ζ) (w : ζ → ℝ) {k : ℝ}
    (hw : ∀ z, law Q Z z ≤ w z)
    (hE : ∀ e z, law Q (fun ω => (E ω, Z ω)) (e, z) ≤ (2 : ℝ) ^ (-k) * w z) :
    (∀ x z, law (fib Q (fun ω => condSel n Q E Z w (E ω) (Z ω)) 0)
        (fun ω => (ptOf p (E ω), Z ω)) (x, z) ≤ w z / n) ∧
    (∀ x z, law (fib Q (fun ω => condSel n Q E Z w (E ω) (Z ω)) 1)
        (fun ω => (lnOf p (E ω), Z ω)) (x, z) ≤ w z / n) ∧
    mass (fib Q (fun ω => condSel n Q E Z w (E ω) (Z ω)) 2) ≤
      ST_C * (n : ℝ) ^ (3 / 2 - ST_prime_field_eps β) * (2 : ℝ) ^ (-k) * ∑ z, w z := by
  classical
  set J : Ω → Fin 3 := fun ω => condSel n Q E Z w (E ω) (Z ω) with hJ
  have hn0 : (0 : ℝ) < n := by exact_mod_cast n.pos
  have hw0 : ∀ z, 0 ≤ w z := fun z => (law_nonneg hQ Z z).trans (hw z)
  -- the light parts
  have light : ∀ (f : ZMod p × ZMod p × ZMod p → ZMod p × ZMod p) (j : Fin 3)
      (hj : ∀ ω, J ω = j → w (Z ω) < n * law Q (fun ω' => (f (E ω'), Z ω')) (f (E ω), Z ω) →
        False) (x z),
      law (fib Q J j) (fun ω => (f (E ω), Z ω)) (x, z) ≤ w z / n := by
    intro f j hj x z
    by_cases hx : w z < n * law Q (fun ω' => (f (E ω'), Z ω')) (x, z)
    · have : law (fib Q J j) (fun ω => (f (E ω), Z ω)) (x, z) = 0 := by
        refine sum_eq_zero fun ω _ => ?_
        unfold fib
        by_cases h1 : (f (E ω), Z ω) = (x, z)
        · by_cases h2 : J ω = j
          · simp only [Prod.mk.injEq] at h1
            exact absurd (by rw [h1.1, h1.2]; exact hx) (hj ω h2)
          · simp [h2]
        · simp [h1]
      rw [this]; exact div_nonneg (hw0 z) hn0.le
    · push_neg at hx
      rw [le_div_iff₀ hn0, mul_comm]
      exact (mul_le_mul_of_nonneg_left (law_fib_le hQ J j _ _) hn0.le).trans hx
  refine ⟨light (ptOf p) 0 (fun ω h1 h2 => ?_), light (lnOf p) 1 (fun ω h1 h2 => ?_), ?_⟩
  · simp only [hJ, condSel] at h1
    by_cases h3 : heavyPt n Q E Z w (Z ω) (ptOf p (E ω)) = false
    · simp only [heavyPt, decide_eq_false_iff_not] at h3; exact h3 h2
    · rw [if_neg h3] at h1; split_ifs at h1 <;> exact absurd h1 (by decide)
  · simp only [hJ, condSel] at h1
    by_cases h3 : heavyPt n Q E Z w (Z ω) (ptOf p (E ω)) = false
    · rw [if_pos h3] at h1; exact absurd h1 (by decide)
    · rw [if_neg h3] at h1
      by_cases h4 : heavyLn n Q E Z w (Z ω) (lnOf p (E ω)) = false
      · simp only [heavyLn, decide_eq_false_iff_not] at h4; exact h4 h2
      · rw [if_neg h4] at h1; exact absurd h1 (by decide)
  -- the bad part
  set S : ζ → Finset (ZMod p × ZMod p) := fun z =>
    univ.filter fun x => w z < n * law Q (fun ω => (ptOf p (E ω), Z ω)) (x, z)
  set T : ζ → Finset (ZMod p × ZMod p) := fun z =>
    univ.filter fun x => w z < n * law Q (fun ω => (lnOf p (E ω), Z ω)) (x, z)
  have hJ2 : ∀ e z, condSel n Q E Z w e z = 2 ↔ ptOf p e ∈ S z ∧ lnOf p e ∈ T z := by
    intro e z
    simp only [condSel, heavyPt, heavyLn, S, T, mem_filter, mem_univ, true_and]
    split_ifs with h1 h2 <;> simp_all
  have hcard : ∀ z, ((univ.filter fun e => condSel n Q E Z w e z = 2).card : ℝ) ≤
      ST_C * (n : ℝ) ^ (3 / 2 - ST_prime_field_eps β) := by
    intro z
    have h1 : (univ.filter fun e => condSel n Q E Z w e z = 2).card ≤
        (Intersections (S z) ((T z).image (Function.uncurry Line.of_equation))).card := by
      refine card_le_card_of_injOn
        (fun e => (ptOf p e, Function.uncurry Line.of_equation (lnOf p e))) ?_ ?_
      · intro e he
        have he' := (hJ2 e z).1 (mem_filter.1 he).2
        simp only [Intersections, coe_filter, Set.mem_setOf_eq, mem_product, mem_image]
        refine ⟨⟨he'.1, lnOf p e, he'.2, rfl⟩, ?_⟩
        simp only [Function.uncurry, lnOf, ptOf]
        rw [mem_of_equation_iff]
      · intro e₁ _ e₂ _ h
        simp only [Prod.mk.injEq] at h
        have h2 := Line.uncurry_of_equation_injective h.2
        simp only [ptOf, lnOf, Prod.mk.injEq] at h h2
        obtain ⟨⟨hb, -⟩, -⟩ := h
        obtain ⟨ha, hc⟩ := h2
        exact Prod.ext ha (Prod.ext hb hc)
    have hS : ((S z).card : ℝ) ≤ n := card_heavy_le hQ _ Z z (hw z)
    have hT : (((T z).image (Function.uncurry Line.of_equation)).card : ℝ) ≤ n :=
      (Nat.cast_le.2 card_image_le).trans (card_heavy_le hQ _ Z z (hw z))
    exact (Nat.cast_le.2 h1).trans
      (ST_prime_field p β hβ (S z) _ n hn1 hn2 (by exact_mod_cast hS) (by exact_mod_cast hT))
  -- sum over the fibres
  have hmass : mass (fib Q J 2) = ∑ z, ∑ e, (if condSel n Q E Z w e z = 2 then (1 : ℝ) else 0) *
      law Q (fun ω => (E ω, Z ω)) (e, z) := by
    have h := sum_law_mul Q (fun ω => (E ω, Z ω))
      (fun ez => if condSel n Q E Z w ez.1 ez.2 = 2 then (1 : ℝ) else 0)
    rw [Fintype.sum_prod_type] at h
    rw [sum_comm, h]
    unfold mass fib
    refine sum_congr rfl fun ω _ => ?_
    simp only [hJ]; split_ifs <;> simp
  rw [hmass, mul_sum]
  refine sum_le_sum fun z _ => ?_
  calc ∑ e, (if condSel n Q E Z w e z = 2 then (1 : ℝ) else 0) * law Q (fun ω => (E ω, Z ω)) (e, z)
      ≤ ∑ e, (if condSel n Q E Z w e z = 2 then (1 : ℝ) else 0) * ((2 : ℝ) ^ (-k) * w z) :=
        sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (hE e z) (by split_ifs <;> norm_num)
    _ = ((univ.filter fun e => condSel n Q E Z w e z = 2).card : ℝ) * ((2 : ℝ) ^ (-k) * w z) := by
        rw [← sum_mul, sum_boole]
    _ ≤ ST_C * (n : ℝ) ^ (3 / 2 - ST_prime_field_eps β) * ((2 : ℝ) ^ (-k) * w z) :=
        mul_le_mul_of_nonneg_right (hcard z) (mul_nonneg (by positivity) (hw0 z))
    _ = _ := by ring

end Prob
