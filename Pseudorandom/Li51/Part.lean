/-
# One part of the proof of [Li23, Lemma 5.1]

In one part of the weights (one good row `j₀ = (j, s)` of the somewhere condensers), with
conditioning `Z = (C₁, R'_j)`:

* fix `W'_{j₀} = Hash(Y', S'_{j₀})`, a function of the `Y` side once `Z` is fixed (`wme_fix`);
* `W_{j₀} = Hash(Y, S_{j₀})` is close to uniform given `S_{j₀}`, `W'_{j₀}` and the whole `X` side
  (`ext_step_weak`: weak seed `S_{j₀}`);
* fix all the other rows `S_i, S'_i` and the output `Z'_{j₀}` of the tampered copy of row `j₀`
  (`X` side): `W_{j₀}` stays close to uniform (`dev_add_other`); now every `W_i, W'_i` is a function
  of the `Y` side and of the conditioning;
* the correlation breaker `acbBits` with the other rows and the tampered rows as copies
  (`acbBits_spec`) makes `Z_{j₀}` close to uniform given everything else;
* the output is `Z_{j₀}` shifted by a function of the conditioning (`dev_shift`).
-/
import Pseudorandom.Li51.Step
import Pseudorandom.Li51.Tools
import Pseudorandom.CB.Concrete

open Finset Cnmc Cnmc.Explicit

namespace Prob

/-! ### Exclusive or of a family of bit strings -/

/-- `⊕_{i ∈ s} f i`. -/
def xorOn {ι : Type} {m : ℕ} (s : Finset ι) (f : ι → Bits m) : Bits m :=
  fun k => decide (∑ i ∈ s, (if f i k then (1 : ZMod 2) else 0) = 1)

lemma zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  revert x; decide

lemma xorOn_univ_eq {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ} (f : ι → Bits m) (j : ι) :
    xorOn univ f = xorB (f j) (xorOn (univ.erase j) f) := by
  funext k
  simp only [xorOn, xorB]
  rw [← add_sum_erase _ _ (mem_univ j)]
  rcases zmod2_cases (∑ i ∈ univ.erase j, (if f i k then (1 : ZMod 2) else 0)) with h | h <;>
    rw [h] <;> cases f j k <;> decide

lemma xorOn_congr {ι : Type} {m : ℕ} (s : Finset ι) {f g : ι → Bits m}
    (h : ∀ i ∈ s, f i = g i) : xorOn s f = xorOn s g := by
  funext k; simp only [xorOn]; rw [sum_congr rfl fun i hi => by rw [h i hi]]

/-- Exclusive or with a fixed string, as a bijection. -/
def xorEquiv {m : ℕ} (v : Bits m) : Bits m ≃ Bits m where
  toFun w := xorB w v
  invFun w := xorB w v
  left_inv w := by funext k; simp [xorB]
  right_inv w := by funext k; simp [xorB]

/-- The output step: if `Out = Z ⊕ rest(C)` and the conditioning `G` is a function of `C`, then
`dev(Out | G) ≤ dev(Z | C)`. -/
lemma dev_xor_shift {Ω C γ : Type} [Fintype Ω] [Fintype C] [DecidableEq C] [Fintype γ]
    [DecidableEq γ] {m : ℕ} (P : Ω → ℝ) (Zj Out : Ω → Bits m) (Cf : Ω → C) (G : Ω → γ)
    (rest : C → Bits m) (g : C → γ) (hO : ∀ ω, Out ω = xorEquiv (rest (Cf ω)) (Zj ω))
    (hG : ∀ ω, G ω = g (Cf ω)) : dev P Out G ≤ dev P Zj Cf := by
  rw [funext hG, funext hO]
  exact (dev_comp_le P _ Cf g).trans (le_of_eq (dev_shift P Zj Cf fun c => xorEquiv (rest c)))

variable {Ω α β ζ ι : Type} [Fintype Ω] [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  [Fintype ζ] [DecidableEq ζ] [Fintype ι] [DecidableEq ι]

/-- The output of the construction: `⊕_i acbBits(x, Hash(y, S_i), ⟨i⟩)`. -/
noncomputable def cbOut (t ℓ u m d b rh : ℕ) (adv : ι → Fin ℓ → Bool) (x y : Bits d)
    (S : ι → Bits (2 * (b + 1))) : Bits m :=
  xorOn univ fun i => acbBits t ℓ u m d rh x (linHash d b rh y (S i)) (adv i)

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 16384 in
/-- **One part.** -/
theorem part_bound (t ℓ u m d b rh uh : ℕ) {Q : Ω → ℝ} (hQ : ∀ ω, 0 ≤ Q ω) {A : Ω → α}
    {B : Ω → β} {Z : Ω → ζ} (hM : Markov Q A Z B) (xf x'f : α → Bits d) (yf y'f : β → Bits d)
    (sf s'f : ι → α → ζ → Bits (2 * (b + 1))) (adv : ι → Fin ℓ → Bool)
    (hadv : Function.Injective adv) (j0 i1 : ι) (hi1 : i1 ≠ j0)
    (s'0 : ζ → Bits (2 * (b + 1))) (hs'0 : ∀ a z, s'f j0 a z = s'0 z) (e : Fin t ≃ Bool × ι)
    {kY kS kX s7 : ℝ}
    (hY : WME Q (fun ω => yf (B ω)) Z kY)
    (hS : WME Q (fun ω => sf j0 (A ω) (Z ω)) Z kS)
    (hX : CondMinEnt Q (fun ω => xf (A ω)) Z kX)
    (hs7 : 1 ≤ s7) (hb : b + 1 ≤ d) (hrh : rh + 3 * uh ≤ b + 1)
    (hlogd : Real.logb 2 d ≤ uh) (hkY : (rh : ℝ) + 2 * uh ≤ kY - rh - s7)
    (hlogX : Real.logb 2 d ≤ u) (hlogY : Real.logb 2 rh ≤ u)
    (hX0n : nqL t ℓ u m 0 ≤ d) (hY0n : nqL t ℓ u m 0 ≤ rh)
    (hkx0 : 2 + ∑ i ∈ range (2 * ℓ), (2 + 4 * t) * (2 * ((bB t ℓ u m i : ℝ) + 1)) + 6 * u +
      (1 + t) * m ≤
        kX - 1 - rh - 2 * (b + 1) - (2 * Fintype.card ι * (2 * (b + 1)) + m))
    (hny : 3 + 2 * ∑ i ∈ range (2 * ℓ), ((1 + t) * (nqL t ℓ u m i : ℝ) +
      2 * (2 * ((bA t ℓ u m i : ℝ) + 1) + t * (2 * ((bA t ℓ u m i : ℝ) + 1))) +
      t * (nqL t ℓ u m (i + 1) : ℝ)) + 3 * u ≤ rh)
    (hsmall : 4 * 9 ^ ℓ * ((2 : ℝ) ^ (2 * ((b : ℝ) + 1) - kS) * (2 : ℝ) ^ (-(uh : ℝ)) +
      2 * (2 : ℝ) ^ (-(u : ℝ))) + (2 : ℝ) ^ (2 * ((b : ℝ) + 1) - kS) * (2 : ℝ) ^ (-(uh : ℝ)) ≤ 1) :
    dev Q (fun ω => cbOut t ℓ u m d b rh adv (xf (A ω)) (yf (B ω)) (fun i => sf i (A ω) (Z ω)))
      (fun ω => (cbOut t ℓ u m d b rh adv (x'f (A ω)) (y'f (B ω)) (fun i => s'f i (A ω) (Z ω)),
        B ω)) ≤
      (9 ^ ℓ * (4 * (2 : ℝ) ^ (-(u : ℝ)) +
        3 * ((2 : ℝ) ^ (2 * ((b : ℝ) + 1) - kS) * (2 : ℝ) ^ (-(uh : ℝ)))) +
        (2 : ℝ) ^ (-s7)) * mass Q := by
  classical
  -- notation
  set c : ℝ := (2 : ℝ) ^ (2 * ((b : ℝ) + 1) - kS) * (2 : ℝ) ^ (-(uh : ℝ)) with hc
  have hc0 : 0 ≤ c := by positivity
  -- step 7: fix `W'_{j₀}` (a function of `B` once `Z` is fixed)
  set fW' : β → ζ → Bits rh := fun b' z => linHash d b rh (y'f b') (s'0 z) with hfW'
  set W' : Ω → Bits rh := fun ω => fW' (B ω) (Z ω) with hW'
  have hcard_rh : (Fintype.card (Bits rh) : ℝ) ≤ (2 : ℝ) ^ (rh : ℝ) := (card_bits rh).le
  obtain ⟨G7, hG7, hloss7, hY7⟩ := wme_fix hQ (Y := fun ω => yf (B ω)) (Z := Z) W' (s := s7)
    hcard_rh hY
  have hG70 : ∀ c, 0 ≤ G7 c := fun c => by rcases hG7 c with h | h <;> rw [h] <;> norm_num
  have hG71 : ∀ c, G7 c ≤ 1 := fun c => by rcases hG7 c with h | h <;> rw [h] <;> norm_num
  set Q7 : Ω → ℝ := fun ω => Q ω * G7 (Z ω, W' ω) with hQ7
  have hQ70 : ∀ ω, 0 ≤ Q7 ω := fun ω => mul_nonneg (hQ ω) (hG70 _)
  have hQ7le : ∀ ω, Q7 ω ≤ Q ω := fun ω => mul_le_of_le_one_right (hQ ω) (hG71 _)
  set Zc : Ω → ζ × Bits rh := fun ω => (Z ω, W' ω) with hZc
  have hM7 : Markov Q7 A Zc B := by
    have h1 := markov_fix_right hQ fW' hM
    exact markov_mul hQ (fun _ zc => G7 zc) h1
  -- the seed keeps its min-entropy
  have hS7 : WME Q7 (fun ω => sf j0 (A ω) (Z ω)) Zc kS := by
    have h1 := wme_other hQ (markov_symm hM) (fun a z => sf j0 a z) fW' hS
    exact wme_mul_cond G7 hG70 h1
  -- step 8: the hash with a weak seed
  have hE := hash_sext (n := d) (b := b) (r := rh) (u := uh) hb hrh hlogd
  have hY8 : WME Q7 (fun ω => yf (B ω)) Zc ((rh : ℝ) + 2 * uh) :=
    wme_mono hQ70 hkY hY7
  have hS8 : ∀ s z, law Q7 (fun ω => (sf j0 (A ω) (Z ω), Zc ω)) (s, z) ≤
      (2 : ℝ) ^ (2 * ((b : ℝ) + 1) - kS) * law Q7 Zc z / Fintype.card (Bits (2 * (b + 1))) := by
    intro s z
    rw [card_bits]
    refine (hS7 s z).trans (le_of_eq ?_)
    rw [mul_div_right_comm, ← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
    congr 2; push_cast; ring
  have h8 := ext_step_weak hQ70 (markov_symm hM7) (fun b' _ => yf b') (fun a zc => sf j0 a zc.1)
    hE hY8 hS8
  -- step 9: fix the seed, the other rows and the tampered output of row `j₀`
  set SB : Ω → Bits (2 * (b + 1)) := fun ω => sf j0 (A ω) (Z ω) with hSB
  set ZB : Ω → (ζ × Bits rh) × Bits (2 * (b + 1)) := fun ω => (Zc ω, SB ω) with hZB
  set Wj : Ω → Bits rh := fun ω => linHash d b rh (yf (B ω)) (SB ω) with hWj
  set fF : α → (ζ × Bits rh) × Bits (2 * (b + 1)) →
      (ι → Bits (2 * (b + 1))) × ((ι → Bits (2 * (b + 1))) × Bits m) :=
    fun a zb => (fun i => sf i a zb.1.1,
      (fun i => s'f i a zb.1.1, acbBits t ℓ u m d rh (x'f a) zb.1.2 (adv j0))) with hfF
  set F : Ω → (ι → Bits (2 * (b + 1))) × ((ι → Bits (2 * (b + 1))) × Bits m) :=
    fun ω => fF (A ω) (ZB ω) with hF
  set Z0 : Ω → ((ζ × Bits rh) × Bits (2 * (b + 1))) ×
      ((ι → Bits (2 * (b + 1))) × ((ι → Bits (2 * (b + 1))) × Bits m)) :=
    fun ω => (ZB ω, F ω) with hZ0
  have hMB : Markov Q7 A ZB B := markov_fix_left hQ70 (fun a zc => sf j0 a zc.1) hM7
  have hM0 : Markov Q7 A Z0 B := markov_fix_left hQ70 fF hMB
  have hdevB : dev Q7 Wj ZB ≤ c * mass Q7 := by
    have h1 : dev Q7 Wj ZB ≤ dev Q7 Wj (fun ω => ((SB ω, A ω), Zc ω)) :=
      dev_comp_le Q7 Wj (fun ω => ((SB ω, A ω), Zc ω))
        (fun p : (Bits (2 * (b + 1)) × α) × (ζ × Bits rh) => (p.2, p.1.1))
    exact h1.trans h8
  have hdev0 : dev Q7 Wj Z0 ≤ c * mass Q7 := by
    rw [dev_add_other hQ70 hMB (S := Wj) ⟨fun b' zb => linHash d b rh (yf b') zb.2, fun _ => rfl⟩
      (F := F) ⟨fF, fun _ => rfl⟩]
    exact hdevB
  -- the min-entropy of `X` given `Z₀`
  have hhalf : mass Q ≤ (2 : ℝ) ^ (1 : ℝ) * mass Q7 := by
    have h2 : (2 : ℝ) ^ (-s7) ≤ 1 / 2 := by
      calc (2 : ℝ) ^ (-s7) ≤ (2 : ℝ) ^ (-1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 1 / 2 := by norm_num
    have := mass_nonneg hQ
    have h3 : mass Q - mass Q7 ≤ (1 / 2) * mass Q :=
      hloss7.trans (mul_le_mul_of_nonneg_right h2 this)
    rw [Real.rpow_one]; linarith
  have hXa : CondMinEnt Q7 (fun ω => xf (A ω)) Z (kX - 1) := cme_of_mass hQ7le hhalf hX
  have hXb := condMinEnt_pair hQ70 W' hcard_rh hXa
  have hcardL : (Fintype.card (Bits (2 * (b + 1))) : ℝ) ≤ (2 : ℝ) ^ (2 * ((b : ℝ) + 1)) := by
    rw [card_bits]; push_cast; exact le_rfl
  have hXc := condMinEnt_pair hQ70 SB hcardL hXb
  have hcardF : (Fintype.card ((ι → Bits (2 * (b + 1))) × ((ι → Bits (2 * (b + 1))) × Bits m)) : ℝ)
      ≤ (2 : ℝ) ^ (2 * (Fintype.card ι : ℝ) * (2 * ((b : ℝ) + 1)) + m) := by
    have e : Fintype.card ((ι → Bits (2 * (b + 1))) × ((ι → Bits (2 * (b + 1))) × Bits m)) =
        2 ^ (2 * Fintype.card ι * (2 * (b + 1)) + m) := by
      simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      rw [← pow_mul, ← pow_add, ← pow_add]; congr 1; ring
    rw [e]; push_cast; rw [← Real.rpow_natCast]; push_cast; exact le_rfl
  have hX0 := condMinEnt_pair hQ70 F hcardF hXc
  -- step 10: the correlation breaker, with sides `(A, Z₀)` and `(B, Z₀)`
  have hM1 := markov_with_cond hM0
  set rr : Fin t → ι := fun c => if (e c).2 = j0 then i1 else (e c).2 with hrr
  have hrrj : ∀ c, rr c ≠ j0 := fun c => by
    simp only [hrr]; split_ifs with h
    · exact hi1
    · exact h
  have hmQ7 := mass_nonneg hQ70
  have h10 := acbBits_spec ℓ u m d rh hQ70 hM1 (fun p => xf p.1)
    (fun c p => if (e c).1 then x'f p.1 else xf p.1)
    (fun p => linHash d b rh (yf p.1) p.2.1.2)
    (fun c p => if (e c).1 then linHash d b rh (y'f p.1) (p.2.2.2.1 (rr c))
      else linHash d b rh (yf p.1) (p.2.2.1 (rr c)))
    (adv j0) (fun c => adv (rr c)) (fun c => hadv.ne (hrrj c)) hlogX hlogY hX0n hY0n hX0 hdev0
    hkx0 hny (by
      have := mul_le_mul_of_nonneg_right hsmall hmQ7
      simp only [hc] at *; nlinarith)
  -- step 11: the output is `Z_{j₀}` shifted by a function of the conditioning
  have hrr_ne : ∀ i, i ≠ j0 → ∀ bt : Bool, rr (e.symm (bt, i)) = i := by
    intro i hi bt; simp only [hrr, Equiv.apply_symm_apply]; rw [if_neg hi]
  obtain ⟨copies, hcopies⟩ : ∃ copies : Ω → Fin t → Bits m, copies = fun ω c =>
      acbBits t ℓ u m d rh (if (e c).1 then x'f (A ω) else xf (A ω))
        (if (e c).1 then linHash d b rh (y'f (B ω)) ((Z0 ω).2.2.1 (rr c))
          else linHash d b rh (yf (B ω)) ((Z0 ω).2.1 (rr c))) (adv (rr c)) := ⟨_, rfl⟩
  obtain ⟨Zj, hZj⟩ : ∃ Zj : Ω → Bits m,
      Zj = fun ω => acbBits t ℓ u m d rh (xf (A ω)) (Wj ω) (adv j0) := ⟨_, rfl⟩
  have hcop_own : ∀ ω i, i ≠ j0 → copies ω (e.symm (false, i)) =
      acbBits t ℓ u m d rh (xf (A ω)) (linHash d b rh (yf (B ω)) (sf i (A ω) (Z ω))) (adv i) := by
    intro ω i hi; rw [hcopies]; simp only [Equiv.apply_symm_apply, hrr_ne i hi false]; rfl
  have hcop_tam : ∀ ω i, i ≠ j0 → copies ω (e.symm (true, i)) =
      acbBits t ℓ u m d rh (x'f (A ω)) (linHash d b rh (y'f (B ω)) (s'f i (A ω) (Z ω)))
        (adv i) := by
    intro ω i hi; rw [hcopies]; simp only [Equiv.apply_symm_apply, hrr_ne i hi true]; rfl
  set Out : Ω → Bits m := fun ω =>
    cbOut t ℓ u m d b rh adv (xf (A ω)) (yf (B ω)) (fun i => sf i (A ω) (Z ω)) with hOut
  set Out' : Ω → Bits m := fun ω =>
    cbOut t ℓ u m d b rh adv (x'f (A ω)) (y'f (B ω)) (fun i => s'f i (A ω) (Z ω)) with hOut'
  have hout : ∀ ω, Out ω = xorEquiv (xorOn (univ.erase j0) fun i => copies ω (e.symm (false, i)))
      (Zj ω) := by
    intro ω
    simp only [hOut, cbOut]
    rw [xorOn_univ_eq _ j0, hZj]
    show xorB _ _ = xorB _ _
    congr 1
    exact xorOn_congr _ fun i hi => (hcop_own ω i (ne_of_mem_erase hi)).symm
  have hout' : ∀ ω, Out' ω = xorOn univ (fun i => if i = j0 then (F ω).2.2
      else copies ω (e.symm (true, i))) := by
    intro ω
    simp only [hOut', cbOut]
    refine xorOn_congr _ fun i _ => ?_
    by_cases hi : i = j0
    · subst hi; rw [if_pos rfl, hs'0]
    · rw [if_neg hi, hcop_tam ω i hi]
  have hmQ7le : mass Q7 ≤ mass Q := sum_le_sum fun ω _ => hQ7le ω
  have hshift : dev Q7 Out (fun ω => (Out' ω, B ω)) ≤
      dev Q7 Zj (fun ω => (Z0 ω, copies ω, (B ω, Z0 ω))) :=
    dev_xor_shift Q7 Zj Out (fun ω => (Z0 ω, copies ω, (B ω, Z0 ω))) (fun ω => (Out' ω, B ω))
      (fun cf => xorOn (univ.erase j0) fun i => cf.2.1 (e.symm (false, i)))
      (fun cf => (xorOn univ (fun i => if i = j0 then cf.1.2.2.2 else cf.2.1 (e.symm (true, i))),
        cf.2.2.1)) hout (fun ω => by rw [hout' ω])
  have h10' : dev Q7 Zj (fun ω => (Z0 ω, copies ω, (B ω, Z0 ω))) ≤
      9 ^ ℓ * (4 * (2 : ℝ) ^ (-(u : ℝ)) * mass Q7 + 3 * (c * mass Q7)) := by
    rw [hZj, hcopies]; exact h10
  calc dev Q Out (fun ω => (Out' ω, B ω))
      ≤ dev Q7 Out (fun ω => (Out' ω, B ω)) + (mass Q - mass Q7) := dev_le_weights' hQ7le _ _
    _ ≤ 9 ^ ℓ * (4 * (2 : ℝ) ^ (-(u : ℝ)) * mass Q7 + 3 * (c * mass Q7)) +
          (2 : ℝ) ^ (-s7) * mass Q := add_le_add (hshift.trans h10') hloss7
    _ ≤ _ := by
        have key : 9 ^ ℓ * (4 * (2 : ℝ) ^ (-(u : ℝ)) * mass Q7 + 3 * (c * mass Q7)) ≤
            9 ^ ℓ * (4 * (2 : ℝ) ^ (-(u : ℝ)) + 3 * c) * mass Q := by
          rw [show 9 ^ ℓ * (4 * (2 : ℝ) ^ (-(u : ℝ)) * mass Q7 + 3 * (c * mass Q7)) =
            9 ^ ℓ * (4 * (2 : ℝ) ^ (-(u : ℝ)) + 3 * c) * mass Q7 by ring]
          exact mul_le_mul_of_nonneg_left hmQ7le (by positivity)
        have e3 : (9 ^ ℓ * (4 * (2 : ℝ) ^ (-(u : ℝ)) + 3 * c) + (2 : ℝ) ^ (-s7)) * mass Q =
            9 ^ ℓ * (4 * (2 : ℝ) ^ (-(u : ℝ)) + 3 * c) * mass Q + (2 : ℝ) ^ (-s7) * mass Q := by ring
        rw [e3]; exact add_le_add key le_rfl

end Prob
