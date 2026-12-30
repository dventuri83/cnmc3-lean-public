/-
# One row of the non-malleable somewhere condenser

In the part of the weights where row `j` of `R = advSRcond(V, α)` has min-entropy given the
tampered row `R'_j` (and `Z = C₁`), the somewhere condenser (`cond_rate`, conditioning
`(R'_j, Z)`) splits the part further along its selector into branches `s`; in branch `s` the row
`S_{j,s}` has rate `0.9` (after removing light fibres, `drop_light`), and `part_bound` applies with
conditioning `(R'_j, Z)` and good row `(j, s)`. The tampered row `S'_{j,s}` is a function of the
conditioning (it is `condRow(R'_j)`). Branches of small mass are bounded by their mass.
-/
import Pseudorandom.Li51.Part
import Pseudorandom.Condenser.Schedule

open Finset Cnmc Cnmc.Explicit

namespace Prob

variable {Ω α β ζ : Type} [Fintype Ω] [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  [Fintype ζ] [DecidableEq ζ]

lemma fib_eq_mul {γ : Type} [DecidableEq γ] (P : Ω → ℝ) (W : Ω → γ) (w : γ) :
    fib P W w = fun ω => P ω * (if W ω = w then 1 else 0) := by
  funext ω; unfold fib; split_ifs <;> simp

lemma dev_le_sum_fib {γ ρ ζ' : Type} [Fintype γ] [DecidableEq γ] [Fintype ρ] [DecidableEq ρ]
    [Nonempty ρ] [Fintype ζ'] [DecidableEq ζ'] (P : Ω → ℝ) (W : Ω → γ) (R : Ω → ρ)
    (C : Ω → ζ') : dev P R C ≤ ∑ w, dev (fib P W w) R C := by
  have h := dev_sum univ (fun w => fib P W w) R C
  rwa [show (fun ω => ∑ w, fib P W w ω) = P from funext (sum_fib P W)] at h

lemma markov_swap {φ : Type} [Fintype φ] [DecidableEq φ] {P : Ω → ℝ} {A : Ω → α} {Z : Ω → ζ}
    {F : Ω → φ} {B : Ω → β} (hM : Markov P A (fun ω => (Z ω, F ω)) B) :
    Markov P A (fun ω => (F ω, Z ω)) B := by
  rintro ⟨f, z⟩
  have e : fib P (fun ω => (F ω, Z ω)) (f, z) = fib P (fun ω => (Z ω, F ω)) (z, f) := by
    funext ω; unfold fib; simp only [Prod.mk.injEq, and_comm]
  rw [e]; exact hM (z, f)

lemma wme_swap {φ γ : Type} [Fintype φ] [DecidableEq φ] [DecidableEq γ] {P : Ω → ℝ}
    {Y : Ω → γ} {Z : Ω → ζ} {F : Ω → φ} {k : ℝ} (h : WME P Y (fun ω => (Z ω, F ω)) k) :
    WME P Y (fun ω => (F ω, Z ω)) k := by
  rintro y ⟨f, z⟩
  have e1 : law P (fun ω => (Y ω, (F ω, Z ω))) (y, (f, z)) =
      law P (fun ω => (Y ω, (Z ω, F ω))) (y, (z, f)) := by
    unfold law; refine sum_congr rfl fun ω _ => ?_; simp only [Prod.mk.injEq, and_comm]
  have e2 : law P (fun ω => (F ω, Z ω)) (f, z) = law P (fun ω => (Z ω, F ω)) (z, f) := by
    unfold law; refine sum_congr rfl fun ω _ => ?_; simp only [Prod.mk.injEq, and_comm]
  rw [e1, e2]; exact h y (z, f)

/-- The rows of the construction: `S_{i,s} = condRow(R_i)`. -/
noncomputable def rowsOf (Pc : PrimeChoice) (m0 I : ℕ) (R : Fin 11 → Bits m0) :
    Fin 11 × (Fin (I + 1) → Bool) → Bits (2 * (lvA m0 I + 1)) :=
  fun i => condRow Pc m0 I i.2 (R i.1)

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 16384 in
/-- **One row.** -/
theorem row_bound (Pc : PrimeChoice) (t ℓ u mo d m0 I rh uh : ℕ) {P : Ω → ℝ} (hP : ∀ ω, 0 ≤ P ω) {A : Ω → α}
    {B : Ω → β} {Z : Ω → ζ} (hM : Markov P A Z B) (xf x'f : α → Bits d) (yf y'f : β → Bits d)
    (rowf row'f : α → ζ → Fin 11 → Bits m0)
    (adv : Fin 11 × (Fin (I + 1) → Bool) → Fin ℓ → Bool) (hadv : Function.Injective adv)
    (e : Fin t ≃ Bool × (Fin 11 × (Fin (I + 1) → Bool))) (j : Fin 11)
    {δc βc kY kX kR e1 e2 s7 : ℝ} (hβc : 0 < βc) (hβδ : βc ≤ δc) (hβ1 : βc ≤ 1)
    (hI1 : 19 / 20 ≤ δc * (3 / (3 - ST_prime_field_eps βc)) ^ (I + 1))
    (hI2 : δc * (3 / (3 - ST_prime_field_eps βc)) ^ (I + 1) ≤ 1 - βc / 2)
    (hL : 280 ≤ ((2 : ℝ) / 3) ^ (I + 1) * m0) (hLδ : 20 ≤ δc * (((2 : ℝ) / 3) ^ (I + 1) * m0))
    (hkR : (⌊δc * m0⌋₊ : ℝ) ≤ kR)
    (hR : WME P (fun ω => rowf (A ω) (Z ω) j) (fun ω => (row'f (A ω) (Z ω) j, Z ω)) kR)
    (hY : WME P (fun ω => yf (B ω)) Z kY)
    (hX : CondMinEnt P (fun ω => xf (A ω)) Z kX)
    (hs7 : 1 ≤ s7) (hb : lvA m0 I + 1 ≤ d) (hrh : rh + 3 * uh ≤ lvA m0 I + 1)
    (hlogd : Real.logb 2 d ≤ uh) (hkY : (rh : ℝ) + 2 * uh ≤ kY - rh - s7)
    (hlogX : Real.logb 2 d ≤ u) (hlogY : Real.logb 2 rh ≤ u)
    (hX0n : nqL t ℓ u mo 0 ≤ d) (hY0n : nqL t ℓ u mo 0 ≤ rh)
    (hkx0 : 2 + ∑ i ∈ range (2 * ℓ), (2 + 4 * t) * (2 * ((bB t ℓ u mo i : ℝ) + 1)) + 6 * u +
      (1 + t) * mo ≤
        (kX - m0 - e2) - 1 - rh - 2 * (lvA m0 I + 1) -
          (2 * Fintype.card (Fin 11 × (Fin (I + 1) → Bool)) * (2 * (lvA m0 I + 1)) + mo))
    (hny : 3 + 2 * ∑ i ∈ range (2 * ℓ), ((1 + t) * (nqL t ℓ u mo i : ℝ) +
      2 * (2 * ((bA t ℓ u mo i : ℝ) + 1) + t * (2 * ((bA t ℓ u mo i : ℝ) + 1))) +
      t * (nqL t ℓ u mo (i + 1) : ℝ)) + 3 * u ≤ rh)
    (hsmall : 4 * 9 ^ ℓ * ((2 : ℝ) ^ (2 * ((lvA m0 I : ℝ) + 1) -
        ((9 / 10 : ℝ) * (2 * ((lvA m0 I : ℝ) + 1)) - e1)) * (2 : ℝ) ^ (-(uh : ℝ)) +
      2 * (2 : ℝ) ^ (-(u : ℝ))) + (2 : ℝ) ^ (2 * ((lvA m0 I : ℝ) + 1) -
        ((9 / 10 : ℝ) * (2 * ((lvA m0 I : ℝ) + 1)) - e1)) * (2 : ℝ) ^ (-(uh : ℝ)) ≤ 1) :
    dev P (fun ω => cbOut t ℓ u mo d (lvA m0 I) rh adv (xf (A ω)) (yf (B ω))
        (rowsOf Pc m0 I (rowf (A ω) (Z ω))))
      (fun ω => (cbOut t ℓ u mo d (lvA m0 I) rh adv (x'f (A ω)) (y'f (B ω))
        (rowsOf Pc m0 I (row'f (A ω) (Z ω))), B ω)) ≤
      ((9 ^ ℓ * (4 * (2 : ℝ) ^ (-(u : ℝ)) + 3 * ((2 : ℝ) ^ (2 * ((lvA m0 I : ℝ) + 1) -
          ((9 / 10 : ℝ) * (2 * ((lvA m0 I : ℝ) + 1)) - e1)) * (2 : ℝ) ^ (-(uh : ℝ)))) +
          (2 : ℝ) ^ (-s7)) +
        (I + 1) * 2 ^ I * ST_C * (2 : ℝ) ^ (-(ST_prime_field_eps βc / 2 *
          (δc * (((2 : ℝ) / 3) ^ (I + 1) * m0) - 5))) +
        2 ^ (I + 1) * ((2 : ℝ) ^ (-e1) + (2 : ℝ) ^ (-e2))) * mass P := by
  classical
  set Rj : Ω → Bits m0 := fun ω => rowf (A ω) (Z ω) j with hRj
  set R'j : Ω → Bits m0 := fun ω => row'f (A ω) (Z ω) j with hR'j
  set Zj : Ω → Bits m0 × ζ := fun ω => (R'j ω, Z ω) with hZj
  set w : Bits m0 × ζ → ℝ := fun z => law P Zj z with hw
  have hw0 : ∀ z, 0 ≤ w z := fun z => law_nonneg hP Zj z
  have hsw : ∑ z, w z = mass P := sum_law P Zj
  have hMj : Markov P A Zj B := markov_swap (markov_fix_left hP (fun a z => row'f a z j) hM)
  have hYj : WME P (fun ω => yf (B ω)) Zj kY :=
    wme_swap (wme_other hP hM (fun b _ => yf b) (fun a z => row'f a z j) hY)
  have hcm0 : (Fintype.card (Bits m0) : ℝ) ≤ (2 : ℝ) ^ (m0 : ℝ) := (card_bits m0).le
  have hXj : CondMinEnt P (fun ω => xf (A ω)) Zj (kX - m0) :=
    condMinEnt_comp (fun p : ζ × Bits m0 => (p.2, p.1)) (condMinEnt_pair hP R'j hcm0 hX)
  have hRr : ∀ x z, law P (fun ω => (Rj ω, Zj ω)) (x, z) ≤
      (2 : ℝ) ^ (-(⌊δc * m0⌋₊ : ℝ)) * w z := fun x z =>
    (hR x z).trans (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)) (hw0 z))
  obtain ⟨G, hrow, hbad⟩ := cond_rate Pc hβc hβδ hβ1 I m0 hI1 hI2 hL hLδ hP Rj Zj w (fun _ => le_rfl)
    hRr
  set Wsel : Ω → Option (Fin (I + 1) → Bool) := fun ω => G (Rj ω) (Zj ω) with hWsel
  set Out : Ω → Bits mo := fun ω => cbOut t ℓ u mo d (lvA m0 I) rh adv (xf (A ω)) (yf (B ω))
    (rowsOf Pc m0 I (rowf (A ω) (Z ω))) with hOut
  set Cd : Ω → Bits mo × β := fun ω => (cbOut t ℓ u mo d (lvA m0 I) rh adv (x'f (A ω)) (y'f (B ω))
    (rowsOf Pc m0 I (row'f (A ω) (Z ω))), B ω) with hCd
  set c1 : ℝ := 9 ^ ℓ * (4 * (2 : ℝ) ^ (-(u : ℝ)) + 3 * ((2 : ℝ) ^ (2 * ((lvA m0 I : ℝ) + 1) -
      ((9 / 10 : ℝ) * (2 * ((lvA m0 I : ℝ) + 1)) - e1)) * (2 : ℝ) ^ (-(uh : ℝ)))) +
      (2 : ℝ) ^ (-s7) with hc1
  have hc10 : 0 ≤ c1 := by positivity
  set c2 : ℝ := (I + 1) * 2 ^ I * ST_C * (2 : ℝ) ^ (-(ST_prime_field_eps βc / 2 *
      (δc * (((2 : ℝ) / 3) ^ (I + 1) * m0) - 5))) with hc2
  set c3 : ℝ := (2 : ℝ) ^ (-e1) + (2 : ℝ) ^ (-e2) with hc3
  -- one branch
  have hbranch : ∀ s, dev (fib P Wsel (some s)) Out Cd ≤
      c1 * mass (fib P Wsel (some s)) + c3 * mass P := by
    intro s
    set h : α → Bits m0 × ζ → ℝ := fun a zj =>
      if G (rowf a zj.2 j) zj = some s then 1 else 0 with hh
    have hh0 : ∀ a zj, 0 ≤ h a zj := fun a zj => by simp only [hh]; split_ifs <;> norm_num
    set Ps : Ω → ℝ := fib P Wsel (some s) with hPs
    have ePs : Ps = fun ω => P ω * h (A ω) (Zj ω) := fib_eq_mul P Wsel (some s)
    have hPs0 : ∀ ω, 0 ≤ Ps ω := fib_nonneg hP Wsel (some s)
    have hMs : Markov Ps A Zj B := by
      rw [ePs]; exact markov_symm (markov_mul hP h (markov_symm hMj))
    have hYs : WME Ps (fun ω => yf (B ω)) Zj kY := by
      rw [ePs]; exact wme_mul hP hMj (fun b _ => yf b) h hh0 hYj
    obtain ⟨Gd, hGd, hlossd, hdrop⟩ := drop_light (γ := Bits (2 * (lvA m0 I + 1))) hPs0 (Z := Zj) w hw0 e1
    have hSd := hdrop (fun ω => condRow Pc m0 I s (Rj ω)) ((9 / 10 : ℝ) * (2 * ((lvA m0 I : ℝ) + 1)))
      (hrow s)
    set Qs : Ω → ℝ := fun ω => Ps ω * Gd (Zj ω) with hQs
    have hQs0 : ∀ ω, 0 ≤ Qs ω := fun ω => mul_nonneg (hPs0 ω) (hGd _).1
    have hQsle : ∀ ω, Qs ω ≤ Ps ω := fun ω => mul_le_of_le_one_right (hPs0 ω) (hGd _).2
    have hPsle : ∀ ω, Ps ω ≤ P ω := fun ω => by
      rw [ePs]; simp only [hh]; split_ifs <;> simp [hP ω]
    have hMQ : Markov Qs A Zj B := markov_mul hPs0 (fun _ zj => Gd zj) hMs
    have hYQ : WME Qs (fun ω => yf (B ω)) Zj kY := wme_mul_cond Gd (fun z => (hGd z).1) hYs
    have hmQs : mass Qs ≤ mass Ps := sum_le_sum fun ω _ => hQsle ω
    have hlossd' : mass Ps - mass Qs ≤ (2 : ℝ) ^ (-e1) * mass P := by rw [← hsw]; exact hlossd
    have hbase : dev Ps Out Cd ≤ dev Qs Out Cd + (2 : ℝ) ^ (-e1) * mass P :=
      (dev_le_weights' hQsle Out Cd).trans (add_le_add le_rfl hlossd')
    have hmP := mass_nonneg hP
    have h2e2 : (0 : ℝ) ≤ (2 : ℝ) ^ (-e2) := by positivity
    by_cases heavy : mass P ≤ (2 : ℝ) ^ e2 * mass Qs
    · have hXQ : CondMinEnt Qs (fun ω => xf (A ω)) Zj (kX - m0 - e2) :=
        cme_of_mass (fun ω => (hQsle ω).trans (hPsle ω)) heavy hXj
      obtain ⟨i1, hi1⟩ := exists_ne ((j, s) : Fin 11 × (Fin (I + 1) → Bool))
      set sfJ : Fin 11 × (Fin (I + 1) → Bool) → α → Bits m0 × ζ → Bits (2 * (lvA m0 I + 1)) :=
        fun i a zj => condRow Pc m0 I i.2 (rowf a zj.2 i.1) with hsfJ
      set s'fJ : Fin 11 × (Fin (I + 1) → Bool) → α → Bits m0 × ζ → Bits (2 * (lvA m0 I + 1)) :=
        fun i a zj => if i = (j, s) then condRow Pc m0 I s zj.1 else condRow Pc m0 I i.2 (row'f a zj.2 i.1)
        with hs'fJ
      have hSd' : WME Qs (fun ω => sfJ (j, s) (A ω) (Zj ω)) Zj
          ((9 / 10 : ℝ) * (2 * ((lvA m0 I : ℝ) + 1)) - e1) := hSd
      have hs'0 : ∀ a zj, s'fJ (j, s) a zj = condRow Pc m0 I s zj.1 := fun a zj => by
        simp only [hs'fJ, if_pos rfl]
      have hpart := part_bound t ℓ u mo d (lvA m0 I) rh uh hQs0 hMQ xf x'f yf y'f sfJ s'fJ
        adv hadv (j, s) i1 hi1 (fun zj => condRow Pc m0 I s zj.1) hs'0 e
        hYQ hSd' hXQ hs7 hb hrh hlogd hkY hlogX hlogY hX0n hY0n hkx0 hny hsmall
      have eO : (fun ω => cbOut t ℓ u mo d (lvA m0 I) rh adv (xf (A ω)) (yf (B ω))
          (fun i => sfJ i (A ω) (Zj ω))) = Out := rfl
      have eC : (fun ω => (cbOut t ℓ u mo d (lvA m0 I) rh adv (x'f (A ω)) (y'f (B ω))
          (fun i => s'fJ i (A ω) (Zj ω)), B ω)) = Cd := by
        funext ω
        simp only [hCd]
        congr 2
        funext i
        by_cases hi : i = (j, s)
        · subst hi; simp only [hs'fJ, if_pos rfl, rowsOf, hZj, hR'j]
        · simp only [hs'fJ, if_neg hi, rowsOf, hZj]
      rw [eO, eC] at hpart
      calc dev Ps Out Cd ≤ dev Qs Out Cd + (2 : ℝ) ^ (-e1) * mass P := hbase
        _ ≤ c1 * mass Qs + (2 : ℝ) ^ (-e1) * mass P := add_le_add hpart le_rfl
        _ ≤ c1 * mass Ps + c3 * mass P := by
            refine add_le_add (mul_le_mul_of_nonneg_left hmQs hc10) ?_
            simp only [hc3]; nlinarith
    · push_neg at heavy
      have hlight : mass Qs ≤ (2 : ℝ) ^ (-e2) * mass P := by
        have : (2 : ℝ) ^ (-e2) * ((2 : ℝ) ^ e2 * mass Qs) = mass Qs := by
          rw [← mul_assoc, ← Real.rpow_add (by norm_num)]; simp
        rw [← this]; exact mul_le_mul_of_nonneg_left heavy.le h2e2
      have hmPs := mass_nonneg hPs0
      calc dev Ps Out Cd ≤ dev Qs Out Cd + (2 : ℝ) ^ (-e1) * mass P := hbase
        _ ≤ mass Qs + (2 : ℝ) ^ (-e1) * mass P := add_le_add (dev_le_mass hQs0 Out Cd) le_rfl
        _ ≤ c1 * mass Ps + c3 * mass P := by
            have := mul_nonneg hc10 hmPs
            simp only [hc3]; nlinarith
  have hfib0 : ∀ o, ∀ ω, 0 ≤ fib P Wsel o ω := fun o => fib_nonneg hP Wsel o
  have hmass_o : ∑ o, mass (fib P Wsel o) = mass P := by
    simp only [mass_fib]; exact sum_law P Wsel
  rw [Fintype.sum_option] at hmass_o
  have hnone0 : 0 ≤ mass (fib P Wsel none) := mass_nonneg (hfib0 none)
  have hcard : (∑ _s : Fin (I + 1) → Bool, c3 * mass P) = 2 ^ (I + 1) * (c3 * mass P) := by
    rw [sum_const, card_univ, nsmul_eq_mul]
    simp [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have hmP := mass_nonneg hP
  calc dev P Out Cd ≤ ∑ o, dev (fib P Wsel o) Out Cd := dev_le_sum_fib P Wsel Out Cd
    _ = dev (fib P Wsel none) Out Cd + ∑ s, dev (fib P Wsel (some s)) Out Cd :=
        Fintype.sum_option _
    _ ≤ mass (fib P Wsel none) + ∑ s, (c1 * mass (fib P Wsel (some s)) + c3 * mass P) :=
        add_le_add (dev_le_mass (hfib0 none) Out Cd) (sum_le_sum fun s _ => hbranch s)
    _ ≤ c2 * mass P + (c1 * mass P + 2 ^ (I + 1) * (c3 * mass P)) := by
        refine add_le_add (by rw [← hsw]; exact hbad) ?_
        rw [sum_add_distrib, hcard, ← mul_sum]
        refine add_le_add (mul_le_mul_of_nonneg_left (by linarith) hc10) le_rfl
    _ = _ := by simp only [hc1, hc2, hc3]; ring

end Prob
