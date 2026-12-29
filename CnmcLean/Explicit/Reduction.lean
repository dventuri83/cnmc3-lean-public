/-
# The code `Π[ℒ, Ext]` and the reduction (Definition 4.2 and Theorem C.8)
-/
import CnmcLean.Explicit.LightCells
import CnmcLean.Explicit.Regular

open Finset

namespace Cnmc

namespace Explicit

-- `Bits n` is `{0,1}^n` (Section2.lean)
export Paper (Bits)

/-- `𝒯_m = {0^{19k} ‖ m}`, as the string `0^{19k} ‖ m` of length `ℓ = 20k`. -/
def target {k : ℕ} (m : Bits k) : Bits (19 * k + k) := Fin.append (fun _ => false) m

/-- Reads the message from an output of the extractor: `some m` on `0^{19k} ‖ m`, `none`
on every other string. -/
def readMsg {k : ℕ} (o : Bits (19 * k + k)) : Option (Bits k) :=
  if ∀ i : Fin (19 * k), o (Fin.castAdd k i) = false then some (fun j => o (Fin.natAdd (19 * k) j))
  else none

lemma readMsg_eq {k : ℕ} (o : Bits (19 * k + k)) (m : Bits k) :
    readMsg o = some m ↔ o = target m := by
  unfold readMsg target
  constructor
  · intro h
    split_ifs at h with h0
    · simp only [Option.some.injEq] at h
      funext i
      refine Fin.addCases (fun i => ?_) (fun j => ?_) i
      · rw [Fin.append_left]; exact h0 i
      · rw [Fin.append_right, ← h]
  · rintro rfl
    rw [ite_eq_left (by intro i; rw [Fin.append_left])]
    simp

variable {Q : Type} [Fintype Q] [DecidableEq Q]

/-- Definition 4.2: the decoder of `Π[L, Ext]`: `Dec(u) = m` if `u ∈ L` and
`Ext(u₁, u₂) = 0^{19k} ‖ m`, and `Dec(u) = ⊥` otherwise. -/
def piDec {k : ℕ} (L : Finset (Word 3 Q)) (Ext : Q → Q → Bits (19 * k + k)) (u : Word 3 Q) :
    Option (Bits k) :=
  if u ∈ L then readMsg (Ext (u 0) (u 1)) else none

omit [Fintype Q] in
lemma piDec_eq {k : ℕ} {L : Finset (Word 3 Q)} {Ext : Q → Q → Bits (19 * k + k)}
    {u : Word 3 Q} {m : Bits k} :
    piDec L Ext u = some m ↔ u ∈ L ∧ Ext (u 0) (u 1) = target m := by
  unfold piDec
  split_ifs with h
  · simp [h, readMsg_eq]
  · simp [h]

/-- The set `𝒯` of accepted outputs. -/
def targets (k : ℕ) : Finset (Bits (19 * k + k)) := univ.image target

lemma card_targets (k : ℕ) : (targets k).card = 2 ^ k := by
  unfold targets
  rw [Finset.card_image_of_injective]
  · simp
  · intro m m' h
    have h1 := (readMsg_eq (target m) m).2 rfl
    rw [h, (readMsg_eq (target m') m').2 rfl] at h1
    exact (Option.some.inj h1).symm

lemma target_ratio (k : ℕ) :
    ((targets k).card : ℝ) / Fintype.card (Bits (19 * k + k)) = (2 : ℝ) ^ (-(19 * k : ℝ)) := by
  rw [card_targets]
  have : (Fintype.card (Bits (19 * k + k)) : ℝ) = (2 : ℝ) ^ (19 * k) * 2 ^ k := by
    simp [pow_add]
  rw [this, Real.rpow_neg (by norm_num)]
  have e : (2 : ℝ) ^ (19 * (k : ℝ)) = 2 ^ (19 * k) := by
    rw [← Real.rpow_natCast]; push_cast; rfl
  rw [e]
  push_cast
  field_simp

/-- The code `Π[ℒ, Ext]` as a `Decoder`; its encoder outputs a uniformly random element of
`Γ_μ`. -/
def piCode {k : ℕ} (L : Finset (Word 3 Q)) (Ext : Q → Q → Bits (19 * k + k)) :
    Decoder 3 Q (Bits k) := ⟨piDec L Ext⟩

/-- `2^x`, the notation of the numerical part. -/
noncomputable abbrev P2 (x : ℝ) : ℝ := (2 : ℝ) ^ x

lemma P2_pos (x : ℝ) : 0 < P2 x := Real.rpow_pos_of_pos (by norm_num) x
lemma P2_add (x y : ℝ) : P2 (x + y) = P2 x * P2 y := Real.rpow_add (by norm_num) x y
lemma P2_mono {x y : ℝ} (h : x ≤ y) : P2 x ≤ P2 y :=
  Real.rpow_le_rpow_of_exponent_le (by norm_num) h
lemma P2_nat (n : ℕ) : P2 n = 2 ^ n := Real.rpow_natCast 2 n
lemma P2_pow (x : ℝ) (n : ℕ) : P2 x ^ n = P2 (x * n) := (Real.rpow_mul_natCast (by norm_num) x n).symm
lemma P2_rpow (x y : ℝ) : P2 x ^ y = P2 (x * y) := (Real.rpow_mul (by norm_num) x y).symm
lemma nu_rpow (n : ℕ) (y : ℝ) : ((2 : ℝ) ^ n) ^ y = P2 (n * y) := by rw [← P2_nat, P2_rpow]

/-- The set `Z'(B, f)` of (LC): at most `z_max` points have `f(γ) = γ`, and the other points lie
in `Z`. -/
lemma lightSet_le {k : ℕ} {C : Decoder 3 Q (Bits k)} {K : Fin 3 → Finset Q} {vh zmax : ℝ}
    (hRL : ∀ X : Fin 3 → Finset Q, (∀ i, X i ⊆ K i) → ((box X).card : ℝ) < vh →
      ((C.valid ∩ box X).card : ℝ) ≤ zmax) (hz : 0 ≤ zmax)
    {B : Fin 3 → Finset Q} (hB : ∀ i, B i ⊆ K i) (f : Tamper 3 Q) :
    ((C.lightSet vh B f).card : ℝ) ≤ zmax + (Zset C.valid B f vh).card := by
  classical
  set S := (C.valid ∩ box B).filter (fun c => f.apply c = c ∧ ((cbSame B f).card : ℝ) < vh)
  have hS : (S.card : ℝ) ≤ zmax := by
    by_cases hl : ((cbSame B f).card : ℝ) < vh
    · refine le_trans ?_ (hRL (fixSide B f) (fun i => (fixSide_subset i).trans (hB i)) hl)
      refine Nat.cast_le.2 (Finset.card_le_card fun c hc => ?_)
      obtain ⟨h1, h2, -⟩ := Finset.mem_filter.1 hc
      obtain ⟨h1, h3⟩ := Finset.mem_inter.1 h1
      exact Finset.mem_inter.2 ⟨h1, mem_cbSame.2 ⟨h3, h2⟩⟩
    · have : S = ∅ := Finset.filter_eq_empty_iff.2 fun c _ h => hl h.2
      rw [this]; simpa using hz
  have hsub : C.lightSet vh B f ⊆ S ∪ Zset C.valid B f vh := by
    intro c hc
    obtain ⟨h1, h | h⟩ := Finset.mem_filter.1 hc
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨h1, h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨h1, h⟩)
  have : ((C.lightSet vh B f).card : ℝ) ≤ S.card + (Zset C.valid B f vh).card := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  linarith

/-- Step (4) of the reduction, cleared of denominators:
`y_abs + 2 ≤ 2^{1-12k} · 2^{-25k-4} m²`, where `a = c_NR`. -/
lemma xi_bound {n k : ℕ} {a c ε : ℝ} (ha : 0 < a) (hac : a ≤ c / 24) (hc : c ≤ 1 / 4)
    (hk : 10 ≤ k) (hkn : (k : ℝ) ≤ a * n / 60) (hε : ε ≤ P2 (-(60 * k))) :
    2 + (P2 (n * (2 - 2 * (c / 4) / 3)) +
      (P2 (-(38 * k)) + 2 * ε) * P2 (2 * n) +
      (2 * P2 (n * (2 - c / 2)) + 6 * P2 (n * (2 - c / 24)) + P2 (n * (2 - a)))) ≤
      P2 (1 - 12 * k) * P2 (2 * n - 25 * k - 4) := by
  have hk' : (10 : ℝ) ≤ k := by exact_mod_cast hk
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hc0 : 0 < c := by linarith
  set g := P2 (n * (2 - a)) with hg
  set h := P2 (2 * n - 37 * k - 4) with hh
  -- `y₁ ≤ 2^{-12k} τ|Γ|`
  have y1 : (P2 (-(38 * k)) + 2 * ε) * P2 (2 * n) ≤ h := by
    have e1 : 2 * P2 (-(60 * (k : ℝ))) ≤ P2 (-(38 * k)) := by
      have : (2 : ℝ) = P2 1 := by simp [P2]
      nth_rewrite 1 [this]; rw [← P2_add]; exact P2_mono (by linarith)
    calc _ ≤ (P2 (-(38 * k)) + P2 (-(38 * k))) * P2 (2 * n) := by
          have := P2_pos (2 * n : ℝ); gcongr; linarith
      _ = P2 1 * P2 (-(38 * k)) * P2 (2 * n) := by
          rw [show P2 1 = 2 by simp [P2]]; ring
      _ ≤ h := by rw [← P2_add, ← P2_add]; exact P2_mono (by linarith)
  -- the other terms
  have m0 : (1 : ℝ) ≤ P2 (n * (c / 4)) := by
    have : P2 0 = 1 := by simp [P2]
    rw [← this]; exact P2_mono (by positivity)
  have m1 : P2 (n * (c / 4)) ≤ g := P2_mono (by gcongr; linarith)
  have m2 : P2 (n * (2 - 2 * (c / 4) / 3)) ≤ g := P2_mono (by gcongr; linarith)
  have m3 : P2 (n * (2 - c / 2)) ≤ g := P2_mono (by gcongr; linarith)
  have m4 : P2 (n * (2 - c / 24)) ≤ g := P2_mono (by gcongr)
  have g0 : 0 < g := P2_pos _
  have y2 : 2 + (P2 (n * (2 - 2 * (c / 4) / 3)) +
      (2 * P2 (n * (2 - c / 2)) + 6 * P2 (n * (2 - c / 24)) + P2 (n * (2 - a)))) ≤ h := by
    have : (16 : ℝ) = P2 4 := by rw [P2]; norm_num
    calc _ ≤ 12 * g := by linarith
      _ ≤ 16 * g := by linarith
      _ ≤ h := by rw [this, hg, ← P2_add]; exact P2_mono (by linarith)
  have e : P2 (1 - 12 * k) * P2 (2 * n - 25 * k - 4) = 2 * h := by
    rw [show (2 : ℝ) * h = P2 1 * h by simp [P2], hh, ← P2_add, ← P2_add]; congr 1; ring
  rw [e]
  linarith

/-- Step (8) of the reduction: the error. Here `d = δ = 2^{-3k}`. -/
lemma final_error {k q : ℕ} (hk : 10 ≤ k) {θp : ℝ} (hθ : θp ≤ 4 * P2 (-(3 * k))) :
    2 ^ k * (P2 (-(2 * k)) + (q + 2) * (4 * P2 (-(3 * k))) + q * θp) /
      (1 - 2 ^ k * (4 * P2 (-(3 * k)))) ≤ P2 (1 - k) + 10 * q * P2 (-(2 * k)) := by
  have hk' : (10 : ℝ) ≤ k := by exact_mod_cast hk
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg _
  set u := P2 (-(k : ℝ)) with hu
  have u0 : 0 < u := P2_pos _
  have u1 : u ≤ 1 / 1024 := by
    refine (P2_mono (by linarith : -(k : ℝ) ≤ -(10 : ℝ))).trans ?_
    rw [P2, Real.rpow_neg (by norm_num)]; norm_num
  have e1 : P2 (-(2 * (k : ℝ))) = u ^ 2 := by rw [hu, P2_pow]; congr 1; push_cast; ring
  have e2 : P2 (-(3 * (k : ℝ))) = u ^ 3 := by rw [hu, P2_pow]; congr 1; push_cast; ring
  have e3 : P2 (1 - (k : ℝ)) = 2 * u := by
    rw [sub_eq_add_neg, P2_add]; simp [P2, hu]
  have e4 : (2 : ℝ) ^ k * u = 1 := by
    rw [← P2_nat, hu, ← P2_add]; simp [P2]
  rw [e2] at hθ
  rw [e1, e2, e3]
  have a1 : (2 : ℝ) ^ k * (4 * u ^ 3) = 4 * u ^ 2 := by
    calc _ = 4 * ((2 : ℝ) ^ k * u) * u ^ 2 := by ring
      _ = _ := by rw [e4]; ring
  have a2 : (2 : ℝ) ^ k * (u ^ 2 + (q + 2) * (4 * u ^ 3) + q * θp) ≤
      u + 8 * u ^ 2 + 8 * q * u ^ 2 := by
    calc _ ≤ (2 : ℝ) ^ k * (u ^ 2 + (q + 2) * (4 * u ^ 3) + q * (4 * u ^ 3)) := by gcongr
      _ = ((2 : ℝ) ^ k * u) * (u + 8 * u ^ 2 + 8 * q * u ^ 2) := by ring
      _ = _ := by rw [e4, one_mul]
  have d0 : 0 < 1 - 4 * u ^ 2 := by nlinarith
  rw [a1, div_le_iff₀ d0]
  refine a2.trans ?_
  have b1 : u + 8 * u ^ 2 ≤ 2 * u * (1 - 4 * u ^ 2) := by
    have : 1 + 8 * u ≤ 2 * (1 - 4 * u ^ 2) := by nlinarith
    nlinarith
  have b2 : 8 * q * u ^ 2 ≤ 10 * q * u ^ 2 * (1 - 4 * u ^ 2) := by
    have h8 : (8 : ℝ) ≤ 10 * (1 - 4 * u ^ 2) := by nlinarith
    have : 0 ≤ q * u ^ 2 := by positivity
    nlinarith
  linarith

set_option maxHeartbeats 1000000 in
/-- Theorem C.8 (reduction). Here `Σ` has `m = 2^n` elements, `β = c/4` and
`η = c/24`. The hypotheses `hRH` and `hNR` are (RH*) and (NR). -/
theorem reduction {n k : ℕ} (hQ : Fintype.card Q = 2 ^ n) {c cNR ε p : ℝ}
    (hc4 : c ≤ 1 / 4) (hcNR : 0 < cNR) (hcNRη : cNR ≤ c / 24)
    (hk : 10 ≤ k) (hkn : (k : ℝ) ≤ cNR * n / 60)
    {K : Fin 3 → Finset Q} (hK : ((2 : ℝ) ^ n) ^ 3 / 8 ≤ (box K).card)
    {L : Finset (Word 3 Q)} (hLK : L ⊆ box K) (hL : IsLatin L)
    {Ext : Q → Q → Bits (19 * k + k)} (hε0 : 0 ≤ ε) (hε : ε ≤ (2 : ℝ) ^ (-(60 * k : ℝ)))
    (hE : IsNMExt Ext ((1 - c) * n) ε)
    (hp : (2 : ℝ) ^ (-(19 * k : ℝ)) / 2 ^ n ≤ p)
    (hRH : RegularHeavy (piCode L Ext) K (((2 : ℝ) ^ n) ^ (3 - c / 4)) p
      ((2 : ℝ) ^ (-(3 * k : ℝ))))
    (hNR : ∀ φ : Fin 3 → Q → Option Q, (Rich L φ (c / 24) : ℝ) ≤ ((2 : ℝ) ^ n) ^ (2 - cNR)) :
    ∃ h : ∀ m, ((piCode L Ext).cls m).Nonempty, ∀ q : ℕ,
      ((piCode L Ext).code h).IsSecure .superStrong q
        ((2 : ℝ) ^ (1 - (k : ℝ)) + 10 * q * (2 : ℝ) ^ (-(2 * k : ℝ))) := by
  classical
  simp only [nu_rpow] at hRH hNR
  set C := piCode L Ext with hC
  have hk' : (10 : ℝ) ≤ k := by exact_mod_cast hk
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hc0 : 0 < c := by linarith
  have hcn : 60 * (k : ℝ) ≤ cNR * n := by linarith
  have hn60 : 60 * (k : ℝ) ≤ n := by nlinarith
  have hβn : 3 ≤ c / 4 * n := by nlinarith
  have hν : (2 : ℝ) ^ n = P2 n := (P2_nat n).symm
  have hcQ : (Fintype.card Q : ℝ) = P2 n := by rw [hQ, ← hν]; push_cast; rfl
  have hν0 := P2_pos n
  set d : ℝ := P2 (-(3 * k)) with hd
  have hd0 : 0 < d := P2_pos _
  have hd1 : d ≤ 1 / 1024 := by
    refine (P2_mono (by linarith : -(3 * (k : ℝ)) ≤ -(10 : ℝ))).trans ?_
    rw [P2, Real.rpow_neg (by norm_num)]; norm_num
  set vh := P2 (n * (3 - c / 4)) with hvh
  have hvh0 : 0 < vh := P2_pos _
  replace hRH : RegularHeavy C K vh p d := hRH
  -- (1) range of `v_h`, and condition (D), and light boxes
  have hmvh : (Fintype.card Q : ℝ) < vh := by
    rw [hcQ]; exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by nlinarith)
  have hKh : vh ≤ ((box K).card : ℝ) := by
    refine le_trans ?_ hK
    have e : ((2 : ℝ) ^ n) ^ 3 / 8 = P2 (3 * n - 3) := by
      have : (8 : ℝ) = P2 3 := by rw [P2]; norm_num
      rw [hν, P2_pow, this, P2, P2, P2, ← Real.rpow_sub (by norm_num)]; congr 1; push_cast; ring
    rw [e]; exact P2_mono (by linarith)
  have hp0 : 0 < p := lt_of_lt_of_le (by positivity) hp
  have hVL : C.valid ⊆ L := by
    intro u hu
    obtain ⟨m, hm⟩ := C.mem_valid.1 hu
    exact (piDec_eq.1 hm).1
  have hVK : C.valid ⊆ box K := hVL.trans hLK
  have hVT : ∀ u ∈ C.valid, Ext (u 0) (u 1) ∈ targets k := by
    intro u hu
    obtain ⟨m, hm⟩ := C.mem_valid.1 hu
    exact Finset.mem_image.2 ⟨m, Finset.mem_univ _, (piDec_eq.1 hm).2.symm⟩
  have hVlat := hL.subset hVL
  set zmax := P2 (n * (2 - 2 * (c / 4) / 3)) with hzmax
  have hz0 : 0 < zmax := P2_pos _
  have hRL : ∀ X : Fin 3 → Finset Q, (∀ i, X i ⊆ K i) → ((box X).card : ℝ) < vh →
      ((C.valid ∩ box X).card : ℝ) ≤ zmax := by
    intro X _ hX
    have h1 : ((C.valid ∩ box X).card : ℝ) ^ 3 ≤ ((box X).card : ℝ) ^ 2 := by
      exact_mod_cast latin_box hVlat X
    refine le_of_pow_le_pow_left₀ (by norm_num : 3 ≠ 0) hz0.le (h1.trans ?_)
    calc ((box X).card : ℝ) ^ 2 ≤ vh ^ 2 := by gcongr
      _ = zmax ^ 3 := by rw [hvh, hzmax, P2_pow, P2_pow]; congr 1; push_cast; ring
  -- (2) size of `Γ`
  set τ := P2 (-(6 * k)) with hτ
  have hτ0 : 0 < τ := P2_pos _
  set v : ℝ := (C.valid.card : ℝ) with hv
  have hvlow : P2 (2 * n - 19 * k - 4) ≤ v := by
    have h1 := (valid_box_bounds C hRH (fun _ => Finset.Subset.refl _) hKh).1
    rw [Finset.inter_eq_left.2 hVK] at h1
    refine le_trans ?_ h1
    have e : P2 (2 * n - 19 * k - 4) = 1 / 2 * (P2 (-(19 * k)) / P2 n) * (P2 n ^ 3 / 8) := by
      have e1 : P2 (-4) = 1 / 16 := by rw [P2, Real.rpow_neg (by norm_num)]; norm_num
      have e2 : P2 (2 * n - 19 * k - 4) = P2 n ^ 2 * P2 (-(19 * k)) * P2 (-4) := by
        rw [P2_pow, ← P2_add, ← P2_add]; congr 1; push_cast; ring
      rw [e2, e1]; field_simp; ring
    rw [e, ← hν]
    have hd2 : (1 : ℝ) / 2 ≤ 1 - d := by linarith
    calc _ ≤ (1 - d) * p * (((2 : ℝ) ^ n) ^ 3 / 8) := by gcongr
      _ ≤ (1 - d) * p * (box K).card := by
        have : 0 ≤ (1 - d) * p := mul_nonneg (by linarith) hp0.le
        gcongr
  have hv0 : 0 < v := (P2_pos _).trans_le hvlow
  have hΓ : C.valid.Nonempty := Finset.card_pos.1 (Nat.cast_pos.1 hv0)
  have hτv : P2 (2 * n - 25 * k - 4) ≤ τ * v := by
    calc P2 (2 * n - 25 * k - 4) = τ * P2 (2 * n - 19 * k - 4) := by
          rw [hτ, ← P2_add]; congr 1; ring
      _ ≤ _ := by gcongr
  have hτv0 : 0 < τ * v := by positivity
  -- (3) the light-cell count (LC)
  set y1 : ℝ := (P2 (-(38 * k)) + 2 * ε) * P2 (2 * n) with hy1
  set y2 : ℝ := 2 * P2 (n * (2 - c / 2)) + 6 * P2 (n * (2 - c / 24)) + P2 (n * (2 - cNR)) with hy2
  set yabs : ℝ := zmax + y1 + y2 with hyabs
  have hy10 : 0 ≤ y1 := by have := P2_pos (-(38 * (k : ℝ))); positivity
  have hy20 : 0 ≤ y2 := by
    have := P2_pos (n * (2 - c / 2)); have := P2_pos (n * (2 - c / 24))
    have := P2_pos (n * (2 - cNR)); positivity
  have : Nontrivial Q := by
    rw [← Fintype.one_lt_card_iff_nontrivial, hQ]
    exact Nat.one_lt_two_pow (by rintro rfl; simp at hβn; linarith)
  have hLC : ∀ B : Fin 3 → Finset Q, (∀ i, B i ⊆ K i) → ∀ f : Tamper 3 Q,
      ((C.lightSet vh B f).card : ℝ) ≤ yabs := by
    intro B hB f
    have h0 := lightSet_le (C := C) hRL hz0.le hB f
    have h1 := (Nat.cast_le (α := ℝ)).2 (card_Zset (V := C.valid) (B := B) (f := f) vh
      (P2 (n * (c / 4))) (P2 (n * (c / 24))))
    push_cast at h1
    have hC1 := card_ZC (B := B) (f := f) hVlat hε0 hE (targets k) hVT (vh := vh)
      (κ := P2 (n * (c / 4))) (S₀ := P2 (n * (1 - c / 2)))
      (by rw [← show P2 0 = 1 by simp [P2]]; exact P2_mono (by positivity)) (P2_pos _)
      (by
        change P2 _ * P2 _ ≤ _
        rw [← P2_add]; exact P2_mono (by nlinarith))
    have hU1 := card_ZU (B := B) (f := f) hVlat (vh := vh) (κ := P2 (n * (c / 4)))
      (R := P2 (n * (c / 24)))
      (by rw [← show P2 0 = 1 by simp [P2]]
          exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by nlinarith))
    have hR1 := card_ZR (V := C.valid) (B := B) (f := f) hVL (η := c / 24) (by positivity)
      Fintype.card_pos
    rw [hcQ, P2_rpow, P2_rpow, P2_rpow, show n * (3 - 6 * (c / 24)) = n * (3 - c / 4) by ring,
      show (n : ℝ) * (6 * (c / 24)) = n * (c / 4) by ring] at hR1
    have hR2 := (Nat.cast_le (α := ℝ).2 hR1).trans (hNR _)
    rw [target_ratio] at hC1
    have t1 : ((B 0).card : ℝ) * (B 1).card ≤ P2 (2 * n) := by
      have hb : ∀ i, ((B i).card : ℝ) ≤ P2 n := fun i => by
        rw [← hcQ]; exact_mod_cast Finset.card_le_univ _
      calc _ ≤ P2 n * P2 n := by gcongr <;> exact hb _
        _ = _ := by rw [← P2_add]; congr 1; ring
    have t2 : ((2 : ℝ) ^ (-(19 * k : ℝ))) ^ 2 = P2 (-(38 * k)) := by
      change P2 _ ^ 2 = _
      rw [P2_pow]; congr 1; push_cast; ring
    rw [t2] at hC1
    have t3 : (P2 (-(38 * k)) + 2 * ε) * (((B 0).card : ℝ) * (B 1).card) ≤ y1 := by
      have := P2_pos (-(38 * (k : ℝ)))
      rw [hy1]; gcongr
    have t4 : P2 (n * (1 - c / 2)) * (Fintype.card Q : ℝ) = P2 (n * (2 - c / 2)) := by
      rw [hcQ, ← P2_add]; congr 1; ring
    have t5 : (Fintype.card Q : ℝ) ^ 2 / P2 (n * (c / 24)) = P2 (n * (2 - c / 24)) := by
      rw [hcQ, P2_pow, P2, P2, ← Real.rpow_sub (by norm_num)]; congr 1; push_cast; ring
    rw [t4] at hC1
    rw [t5] at hU1
    simp only [hyabs, hy2]
    linarith
  -- (4) all the errors relative to `τ|Γ|`
  have hΞ : 2 + yabs ≤ d * (τ * v) := by
    have h1 := xi_bound (n := n) (k := k) (a := cNR) (c := c) (ε := ε) hcNR hcNRη hc4 hk hkn hε
    calc _ ≤ P2 (1 - 12 * k) * P2 (2 * n - 25 * k - 4) := by
          simp only [hyabs, hy1, hy2, hzmax]; linarith
      _ ≤ d * (τ * v) := by
          have := P2_pos (1 - 12 * (k : ℝ))
          gcongr
          exact P2_mono (by linarith)
  -- (5) condition (RL), which gives (UH), (BAL) and (E) by Lemma C.1
  have hN : zmax < τ * v := by
    have : d * (τ * v) ≤ 1 / 2 * (τ * v) := by gcongr; linarith
    linarith
  -- (6) the number `ε₀`
  have hY : yabs / (τ * v) ≤ d := by rw [div_le_iff₀ hτv0]; linarith
  -- `v_h ≥ m²` and `p v_h ≥ 2^{41k}`
  have hvh2 : P2 (2 * n) ≤ vh := P2_mono (by nlinarith)
  have hpvh : P2 (41 * k) ≤ p * vh := by
    calc P2 (41 * k) ≤ P2 (-(19 * k) - n) * P2 (2 * n) := by
          rw [← P2_add]; exact P2_mono (by linarith)
      _ ≤ p * vh := by
          refine mul_le_mul ?_ hvh2 (P2_pos _).le hp0.le
          refine le_trans (le_of_eq ?_) hp
          simp only [hν, P2]; rw [Real.rpow_sub (by norm_num)]
  -- both `1/v_h` and `1/(p v_h)` are at most `δ/8`
  have h14 : ∀ y : ℝ, P2 (3 * k) * 8 ≤ y → 1 / y ≤ d / 8 := by
    intro y hy
    have e : d * P2 (3 * k) = 1 := by rw [hd, ← P2_add]; simp [P2]
    have h3 := P2_pos (3 * (k : ℝ))
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have h8 : (8 : ℝ) = P2 3 := by rw [P2]; norm_num
  have hinv1 : 1 / vh ≤ d / 8 := h14 _ (by
    rw [h8, ← P2_add]; exact (P2_mono (by linarith)).trans hvh2)
  have hinv2 : 1 / (p * vh) ≤ d / 8 := h14 _ (by
    rw [h8, ← P2_add]; exact (P2_mono (by linarith)).trans hpvh)
  set ε₀ : ℝ := ((2 + 1 / vh) * d + 1 / (p * vh)) / (1 - d) + yabs / (τ * v) with hε₀
  have hε₀0 : 0 ≤ ε₀ := by
    have : 0 < 1 - d := by linarith
    positivity
  have hε₀4 : ε₀ ≤ 4 * d := by
    have h1 : ((2 + 1 / vh) * d + 1 / (p * vh)) / (1 - d) ≤ 9 / 4 * d / (1 - d) := by
      refine div_le_div_of_nonneg_right ?_ (by linarith)
      nlinarith
    have h2 : 9 / 4 * d / (1 - d) ≤ 3 * d := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    linarith
  have hM : (Fintype.card (Bits k) : ℝ) = 2 ^ k := by simp
  have h2k : (2 : ℝ) ^ k * (4 * d) < 1 := by
    have : (2 : ℝ) ^ k * (4 * d) = 4 * P2 (-(2 * k)) := by
      rw [← P2_nat, hd, mul_left_comm, ← P2_add]; congr 2; ring
    rw [this]
    have : P2 (-(2 * (k : ℝ))) ≤ 1 / 1024 := by
      refine (P2_mono (by linarith : -(2 * (k : ℝ)) ≤ -(10 : ℝ))).trans ?_
      rw [P2, Real.rpow_neg (by norm_num)]; norm_num
    linarith
  obtain ⟨h, hsec⟩ := C.criterion (by norm_num) (by rw [hQ]; exact Nat.one_lt_two_pow (by
      rintro rfl; simp at hβn; linarith)) hΓ K hVK (τ := τ) (vh := vh) (p := p) (δE := d) (δU := d)
    (δb := d) (yabs := yabs) hτ0
    (by rw [← show P2 0 = 1 by simp [P2]]; exact P2_mono (by linarith)) hmvh hp0 hd0.le (by linarith)
    hd0.le hd0.le (by positivity)
    (by rw [hM]; exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hε₀4 (by positivity)) h2k)
    (fun T hT => hVlat.injOn T hT)
    (fun X hX hh => (valid_box_bounds C hRH hX hh).2)
    (fun B hB hm => regular_e C hRH (fun X hX hl => (hRL X hX hl).trans_lt hN) hB hm)
    (fun X hX hh => regular_bal C hRH hX hh) (fun B hB _ f => hLC B hB f)
  refine ⟨h, fun q => ?_⟩
  -- (7) the number `θ₊`
  set θp : ℝ := (1 + d) / ((1 - d) * (1 - Fintype.card Q / vh)) - 1 + (yabs + 2) / (τ * C.valid.card)
    with hθp
  have hθ : θp ≤ 4 * d := by
    have q0 : (Fintype.card Q : ℝ) / vh ≤ d / 4 := by
      rw [div_le_iff₀ hvh0, hcQ, hvh, hd]
      have : (4 : ℝ) = P2 2 := by rw [P2]; norm_num
      rw [this, P2, P2, P2, P2, ← Real.rpow_sub (by norm_num), ← Real.rpow_add (by norm_num)]
      exact P2_mono (by nlinarith)
    have a0 : (yabs + 2) / (τ * C.valid.card) ≤ d := by
      rw [div_le_iff₀ hτv0]; linarith
    have a1 : 1 - 5 / 4 * d ≤ (1 - d) * (1 - Fintype.card Q / vh) := by
      have h0 : (0 : ℝ) ≤ Fintype.card Q / vh := by positivity
      nlinarith
    have a2 : (1 + d) / ((1 - d) * (1 - Fintype.card Q / vh)) ≤ 1 + 3 * d := by
      calc _ ≤ (1 + d) / (1 - 5 / 4 * d) := by gcongr; linarith
        _ ≤ _ := by rw [div_le_iff₀ (by linarith)]; nlinarith
    linarith
  -- (8) the error
  have hfin := final_error (q := q) hk (le_refl (4 * P2 (-(3 * (k : ℝ)))))
  have eτ : τ ^ (1 / ((3 : ℕ) : ℝ)) = P2 (-(2 * k)) := by
    rw [hτ, P2_rpow]; congr 1; push_cast; ring
  have hs := hsec q
  rw [hM, eτ] at hs
  intro μ₀ μ₁ hμ A
  exact (hs μ₀ μ₁ hμ A).trans ((error_mono (by positivity) (P2_pos _).le hε₀0 hε₀4 hθ
    (by positivity) (Nat.cast_nonneg q) h2k).trans hfin)

end Explicit

end Cnmc
