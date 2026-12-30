/-
# The chain of fixings of [Li23, Lemma 5.1], before the rows

From the product weights `P = PX ⊗ PY` (sides `A = (X, X')`, `B = (Y, Y')`, independent):

1. `V = v(X, Y₁)` is close to uniform given `C₁ = (Y₁, Y₁')` (hypothesis `hIP`, from the inner
   product extractor);
2. fix `C₁` (`wme_fix`): `Y` keeps worst-case min-entropy;
3. cap `V` (`exists_cap_wme`): `V` has worst-case min-entropy `log |V| - 2` given `C₁`;
4. split along the non-malleable somewhere condenser (`nmsc_split`): parts `P_j`, `j < 11`;
5. `row_bound` in every part of non-negligible mass; sum over the parts.
-/
import Pseudorandom.Li51.Row
import Pseudorandom.Li51.Cap
import Pseudorandom.Li51.NMSC

open Finset Cnmc Cnmc.Explicit AdvCB

namespace Prob

variable {Ω α β Y1 Adv : Type} [Fintype Ω] [Fintype α] [DecidableEq α] [Fintype β]
  [DecidableEq β] [Fintype Y1] [DecidableEq Y1]

lemma wme_unit_pair {γ ζ : Type} [DecidableEq γ] [Fintype ζ] [DecidableEq ζ] {P : Ω → ℝ}
    {Y : Ω → γ} {Z : Ω → ζ} {k : ℝ} (h : WME P Y (fun ω => ((), Z ω)) k) : WME P Y Z k := by
  intro y z
  have h1 := h y ((), z)
  have e1 : law P (fun ω => (Y ω, ((), Z ω))) (y, ((), z)) = law P (fun ω => (Y ω, Z ω)) (y, z) := by
    unfold law; refine sum_congr rfl fun ω _ => ?_; simp
  have e2 : law P (fun ω => ((), Z ω)) ((), z) = law P Z z := by
    unfold law; refine sum_congr rfl fun ω _ => ?_; simp
  rwa [e1, e2] at h1

lemma wme_of_minEnt {γ : Type} [DecidableEq γ] {P : Ω → ℝ} {Y : Ω → γ} {k : ℝ}
    (h : MinEnt P Y k) : WME P Y (fun _ => ()) k := by
  intro y z
  have e1 : law P (fun ω => (Y ω, ())) (y, z) = law P Y y := by
    unfold law; refine sum_congr rfl fun ω _ => ?_; simp
  have e2 : law P (fun _ : Ω => ()) z = mass P := by
    unfold law mass; refine sum_congr rfl fun ω _ => ?_; simp
  rw [e1, e2]; exact h y

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 16384 in
/-- **The chain of fixings.** -/
theorem chain_bound (Pc : PrimeChoice) (t ℓ u mo d m0 I rh uh : ℕ) {P : Ω → ℝ} (hP : ∀ ω, 0 ≤ P ω) {A : Ω → α}
    {B : Ω → β} (hI : Indep P A B) (xf x'f : α → Bits d) (yf y'f : β → Bits d)
    (y1f : Bits d → Y1) (vf : Bits d → Y1 → Fin 10 → Bits m0)
    {cnd : (Fin 10 → Bits m0) → Adv → Fin 11 → Bits m0} {kC kR εC : ℝ}
    (hC : IsNMSCond cnd kC ((2 : ℝ) ^ (-kR)) εC) {a a' : Adv} (ha : a ≠ a')
    (adv : Fin 11 × (Fin (I + 1) → Bool) → Fin ℓ → Bool) (hadv : Function.Injective adv)
    (e : Fin t ≃ Bool × (Fin 11 × (Fin (I + 1) → Bool)))
    {D l1 s1 e3 kX0 kY0 : ℝ}
    (hIP : dev P (fun ω => vf (xf (A ω)) (y1f (yf (B ω))))
      (fun ω => (y1f (yf (B ω)), y1f (y'f (B ω)))) ≤ D * mass P)
    (hX : MinEnt P (fun ω => xf (A ω)) kX0) (hY : MinEnt P (fun ω => yf (B ω)) kY0)
    (hl1 : (Fintype.card (Y1 × Y1) : ℝ) ≤ (2 : ℝ) ^ l1) (hD : 0 ≤ D)
    (h6D : 6 * D + (2 : ℝ) ^ (-s1) ≤ 1) (hkC : kC ≤ 10 * m0 - 2) (hεC : 0 ≤ εC)
    -- the parameters of a row
    {δc βc e1 e2 s7 : ℝ} (hβc : 0 < βc) (hβδ : βc ≤ δc) (hβ1 : βc ≤ 1)
    (hI1 : 19 / 20 ≤ δc * (3 / (3 - ST_prime_field_eps βc)) ^ (I + 1))
    (hI2 : δc * (3 / (3 - ST_prime_field_eps βc)) ^ (I + 1) ≤ 1 - βc / 2)
    (hL : 280 ≤ ((2 : ℝ) / 3) ^ (I + 1) * m0) (hLδ : 20 ≤ δc * (((2 : ℝ) / 3) ^ (I + 1) * m0))
    (hkR : (⌊δc * m0⌋₊ : ℝ) ≤ kR)
    (hs7 : 1 ≤ s7) (hb : lvA m0 I + 1 ≤ d) (hrh : rh + 3 * uh ≤ lvA m0 I + 1)
    (hlogd : Real.logb 2 d ≤ uh) (hkY : (rh : ℝ) + 2 * uh ≤ (kY0 - l1 - s1) - rh - s7)
    (hlogX : Real.logb 2 d ≤ u) (hlogY : Real.logb 2 rh ≤ u)
    (hX0n : nqL t ℓ u mo 0 ≤ d) (hY0n : nqL t ℓ u mo 0 ≤ rh)
    (hkx0 : 2 + ∑ i ∈ range (2 * ℓ), (2 + 4 * t) * (2 * ((bB t ℓ u mo i : ℝ) + 1)) + 6 * u +
      (1 + t) * mo ≤
        ((kX0 - 1 - e3) - m0 - e2) - 1 - rh - 2 * (lvA m0 I + 1) -
          (2 * Fintype.card (Fin 11 × (Fin (I + 1) → Bool)) * (2 * (lvA m0 I + 1)) + mo))
    (hny : 3 + 2 * ∑ i ∈ range (2 * ℓ), ((1 + t) * (nqL t ℓ u mo i : ℝ) +
      2 * (2 * ((bA t ℓ u mo i : ℝ) + 1) + t * (2 * ((bA t ℓ u mo i : ℝ) + 1))) +
      t * (nqL t ℓ u mo (i + 1) : ℝ)) + 3 * u ≤ rh)
    (hsmall : 4 * 9 ^ ℓ * ((2 : ℝ) ^ (2 * ((lvA m0 I : ℝ) + 1) -
        ((9 / 10 : ℝ) * (2 * ((lvA m0 I : ℝ) + 1)) - e1)) * (2 : ℝ) ^ (-(uh : ℝ)) +
      2 * (2 : ℝ) ^ (-(u : ℝ))) + (2 : ℝ) ^ (2 * ((lvA m0 I : ℝ) + 1) -
        ((9 / 10 : ℝ) * (2 * ((lvA m0 I : ℝ) + 1)) - e1)) * (2 : ℝ) ^ (-(uh : ℝ)) ≤ 1) :
    dev P (fun ω => cbOut t ℓ u mo d (lvA m0 I) rh adv (xf (A ω)) (yf (B ω))
        (rowsOf Pc m0 I (cnd (vf (xf (A ω)) (y1f (yf (B ω)))) a)))
      (fun ω => (cbOut t ℓ u mo d (lvA m0 I) rh adv (x'f (A ω)) (y'f (B ω))
        (rowsOf Pc m0 I (cnd (vf (x'f (A ω)) (y1f (y'f (B ω)))) a')), B ω)) ≤
      ((2 : ℝ) ^ (-s1) + 3 * D + εC + 11 * (2 : ℝ) ^ (-e3) +
        (((9 ^ ℓ * (4 * (2 : ℝ) ^ (-(u : ℝ)) + 3 * ((2 : ℝ) ^ (2 * ((lvA m0 I : ℝ) + 1) -
          ((9 / 10 : ℝ) * (2 * ((lvA m0 I : ℝ) + 1)) - e1)) * (2 : ℝ) ^ (-(uh : ℝ)))) +
          (2 : ℝ) ^ (-s7)) +
        (I + 1) * 2 ^ I * ST_C * (2 : ℝ) ^ (-(ST_prime_field_eps βc / 2 *
          (δc * (((2 : ℝ) / 3) ^ (I + 1) * m0) - 5))) +
        2 ^ (I + 1) * ((2 : ℝ) ^ (-e1) + (2 : ℝ) ^ (-e2))))) * mass P := by
  classical
  set gZ : β → Y1 × Y1 := fun b => (y1f (yf b), y1f (y'f b)) with hgZ
  set Z1 : Ω → Y1 × Y1 := fun ω => gZ (B ω) with hZ1
  have hM : Markov P A Z1 B := fun z => indep_fib_right hP gZ z hI
  have hmP := mass_nonneg hP
  -- step 2: fix `C₁`
  obtain ⟨G1, hG1, hloss1, hY1u⟩ := wme_fix hP (Z := fun _ : Ω => ()) Z1 (s := s1) hl1
    (wme_of_minEnt hY)
  set g1 : Y1 × Y1 → ℝ := fun z => G1 ((), z) with hg1
  have hg101 : ∀ z, 0 ≤ g1 z ∧ g1 z ≤ 1 := fun z => by
    rcases hG1 ((), z) with h | h <;> simp only [hg1, h] <;> norm_num
  set P1 : Ω → ℝ := fun ω => P ω * g1 (Z1 ω) with hP1
  have hP10 : ∀ ω, 0 ≤ P1 ω := fun ω => mul_nonneg (hP ω) (hg101 _).1
  have hP1le : ∀ ω, P1 ω ≤ P ω := fun ω => mul_le_of_le_one_right (hP ω) (hg101 _).2
  have hY1 : WME P1 (fun ω => yf (B ω)) Z1 (kY0 - l1 - s1) := wme_unit_pair hY1u
  have hM1 : Markov P1 A Z1 B := markov_mul hP (fun _ z => g1 z) hM
  have hX1 : CondMinEnt P1 (fun ω => xf (A ω)) Z1 kX0 :=
    wme_cme (wme_mul_cond g1 (fun z => (hg101 z).1)
      (wme_of_indep hP (indep_comp xf gZ hI) hX))
  have hdev1 : dev P1 (fun ω => vf (xf (A ω)) (Z1 ω).1) Z1 ≤ D * mass P :=
    (dev_mul_cond P _ Z1 g1 hg101).trans hIP
  -- step 3: cap `V`
  obtain ⟨w, hw, hloss2, hV2⟩ := exists_cap_wme hP10 (Z := Z1) (B := A)
    (V := fun ω => vf (xf (A ω)) (Z1 ω).1) (fun a z => vf (xf a) z.1) (fun _ => rfl) hdev1
  set P2 : Ω → ℝ := fun ω => P1 ω * w (A ω) (Z1 ω) with hP2
  have hP20 : ∀ ω, 0 ≤ P2 ω := fun ω => mul_nonneg (hP10 ω) (hw _ _).1
  have hP2le : ∀ ω, P2 ω ≤ P1 ω := fun ω => mul_le_of_le_one_right (hP10 ω) (hw _ _).2
  have hM2 : Markov P2 A Z1 B := markov_symm (markov_mul hP10 w (markov_symm hM1))
  have hY2 : WME P2 (fun ω => yf (B ω)) Z1 (kY0 - l1 - s1) :=
    wme_mul hP10 hM1 (fun b _ => yf b) w (fun a z => (hw a z).1) hY1
  have hm1 : mass P - mass P1 ≤ (2 : ℝ) ^ (-s1) * mass P := hloss1
  have hhalf : mass P1 ≤ (2 : ℝ) ^ (1 : ℝ) * mass P2 := by
    rw [Real.rpow_one]
    have h2s : 0 ≤ (2 : ℝ) ^ (-s1) := by positivity
    nlinarith
  have hX2 : CondMinEnt P2 (fun ω => xf (A ω)) Z1 (kX0 - 1) := cme_of_mass hP2le hhalf hX1
  have hlogV : Real.logb 2 (Fintype.card (Fin 10 → Bits m0)) = 10 * m0 := by
    have : (Fintype.card (Fin 10 → Bits m0) : ℝ) = (2 : ℝ) ^ ((10 * m0 : ℕ) : ℝ) := by
      rw [Real.rpow_natCast]
      simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      push_cast; rw [← pow_mul]; ring_nf
    rw [this, Real.logb_rpow (by norm_num) (by norm_num)]; push_cast; ring
  rw [hlogV] at hV2
  -- step 4: split along the non-malleable somewhere condenser
  set gVV : α → Y1 × Y1 → (Fin 10 → Bits m0) × (Fin 10 → Bits m0) :=
    fun x z => (vf (xf x) z.1, vf (x'f x) z.2) with hgVV
  obtain ⟨h, hh0, hh1, hmass, hrow⟩ := nmsc_split hP20 (A := A) (Z := Z1) gVV hC rfl ha
    (wme_mono hP20 hkC hV2)
  -- step 5: every part
  set Out : Ω → Bits mo := fun ω => cbOut t ℓ u mo d (lvA m0 I) rh adv (xf (A ω)) (yf (B ω))
    (rowsOf Pc m0 I (cnd (vf (xf (A ω)) (y1f (yf (B ω)))) a)) with hOut
  set Cd : Ω → Bits mo × β := fun ω => (cbOut t ℓ u mo d (lvA m0 I) rh adv (x'f (A ω)) (y'f (B ω))
    (rowsOf Pc m0 I (cnd (vf (x'f (A ω)) (y1f (y'f (B ω)))) a')), B ω) with hCd
  set cR : ℝ := ((9 ^ ℓ * (4 * (2 : ℝ) ^ (-(u : ℝ)) + 3 * ((2 : ℝ) ^ (2 * ((lvA m0 I : ℝ) + 1) -
      ((9 / 10 : ℝ) * (2 * ((lvA m0 I : ℝ) + 1)) - e1)) * (2 : ℝ) ^ (-(uh : ℝ)))) +
      (2 : ℝ) ^ (-s7)) +
    (I + 1) * 2 ^ I * ST_C * (2 : ℝ) ^ (-(ST_prime_field_eps βc / 2 *
      (δc * (((2 : ℝ) / 3) ^ (I + 1) * m0) - 5))) +
    2 ^ (I + 1) * ((2 : ℝ) ^ (-e1) + (2 : ℝ) ^ (-e2))) with hcR
  have hcR0 : 0 ≤ cR := by positivity
  set Pj : Fin 11 → Ω → ℝ := fun j ω => P2 ω * h j (A ω) (Z1 ω) with hPj
  have hhle : ∀ j x z, h j x z ≤ 1 := fun j x z =>
    (single_le_sum (f := fun j' => h j' x z) (fun j' _ => hh0 j' x z) (mem_univ j)).trans (hh1 x z)
  have hPj0 : ∀ j ω, 0 ≤ Pj j ω := fun j ω => mul_nonneg (hP20 ω) (hh0 _ _ _)
  have hPjle : ∀ j ω, Pj j ω ≤ P2 ω := fun j ω => mul_le_of_le_one_right (hP20 ω) (hhle _ _ _)
  have hpart : ∀ j, dev (Pj j) Out Cd ≤ cR * mass (Pj j) + (2 : ℝ) ^ (-e3) * mass P2 := by
    intro j
    have hMj : Markov (Pj j) A Z1 B := markov_symm (markov_mul hP20 (h j) (markov_symm hM2))
    have hYj : WME (Pj j) (fun ω => yf (B ω)) Z1 (kY0 - l1 - s1) :=
      wme_mul hP20 hM2 (fun b _ => yf b) (h j) (hh0 j) hY2
    by_cases heavy : mass P2 ≤ (2 : ℝ) ^ e3 * mass (Pj j)
    · have hXj : CondMinEnt (Pj j) (fun ω => xf (A ω)) Z1 (kX0 - 1 - e3) :=
        cme_of_mass (hPjle j) heavy hX2
      have hr := row_bound Pc t ℓ u mo d m0 I rh uh (hPj0 j) hMj xf x'f yf y'f
        (fun x z => cnd (vf (xf x) z.1) a) (fun x z => cnd (vf (x'f x) z.2) a') adv hadv e j
        hβc hβδ hβ1 hI1 hI2 hL hLδ hkR (hrow j) hYj hXj hs7 hb hrh hlogd hkY hlogX hlogY
        hX0n hY0n hkx0 hny hsmall
      have := mul_nonneg (show (0 : ℝ) ≤ (2 : ℝ) ^ (-e3) by positivity) (mass_nonneg hP20)
      exact hr.trans (le_add_of_nonneg_right this)
    · push_neg at heavy
      have hlight : mass (Pj j) ≤ (2 : ℝ) ^ (-e3) * mass P2 := by
        have e' : (2 : ℝ) ^ (-e3) * ((2 : ℝ) ^ e3 * mass (Pj j)) = mass (Pj j) := by
          rw [← mul_assoc, ← Real.rpow_add (by norm_num)]; simp
        rw [← e']; exact mul_le_mul_of_nonneg_left heavy.le (by positivity)
      have := mul_nonneg hcR0 (mass_nonneg (hPj0 j))
      exact (dev_le_mass (hPj0 j) Out Cd).trans (by linarith)
  -- step 6: sum over the parts
  set S : Ω → ℝ := fun ω => ∑ j, Pj j ω with hS
  have hSle : ∀ ω, S ω ≤ P2 ω := fun ω => by
    simp only [hS, hPj]; rw [← mul_sum]
    exact mul_le_of_le_one_right (hP20 ω) (hh1 _ _)
  have hmS : mass S = ∑ j, mass (Pj j) := by unfold mass; rw [sum_comm]
  have hmP2 : mass P2 ≤ mass P := sum_le_sum fun ω _ => (hP2le ω).trans (hP1le ω)
  have hmSP : mass S ≤ mass P := (sum_le_sum fun ω _ => hSle ω).trans hmP2
  have hmP20 := mass_nonneg hP20
  calc dev P Out Cd ≤ dev P2 Out Cd + (mass P - mass P2) :=
        dev_le_weights' (fun ω => (hP2le ω).trans (hP1le ω)) Out Cd
    _ ≤ (dev S Out Cd + (mass P2 - mass S)) + (mass P - mass P2) :=
        add_le_add (dev_le_weights' hSle Out Cd) le_rfl
    _ ≤ ((∑ j, (cR * mass (Pj j) + (2 : ℝ) ^ (-e3) * mass P2)) + (mass P2 - mass S)) +
          (mass P - mass P2) :=
        add_le_add (add_le_add ((dev_sum univ Pj Out Cd).trans (sum_le_sum fun j _ => hpart j))
          le_rfl) le_rfl
    _ ≤ _ := by
        rw [sum_add_distrib, ← mul_sum, ← hmS, sum_const, card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        push_cast
        have h1 : mass P2 - mass S ≤ εC * mass P := by
          have := hmass; rw [← hmS] at this
          nlinarith
        have h2 : mass P - mass P2 ≤ (2 : ℝ) ^ (-s1) * mass P + 3 * D * mass P := by
          linarith
        have h3 : cR * mass S ≤ cR * mass P := mul_le_mul_of_nonneg_left hmSP hcR0
        have h4 : (11 : ℝ) * ((2 : ℝ) ^ (-e3) * mass P2) ≤ 11 * ((2 : ℝ) ^ (-e3) * mass P) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmP2 (by positivity)) (by norm_num)
        have e5 : ((2 : ℝ) ^ (-s1) + 3 * D + εC + 11 * (2 : ℝ) ^ (-e3) + cR) * mass P =
            (2 : ℝ) ^ (-s1) * mass P + 3 * D * mass P + εC * mass P +
              11 * ((2 : ℝ) ^ (-e3) * mass P) + cR * mass P := by ring
        rw [e5]; linarith

end Prob
