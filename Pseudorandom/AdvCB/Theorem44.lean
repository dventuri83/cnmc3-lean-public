/-
# [Li23, Theorem 4.4]: the non-malleable somewhere condenser with advice

[Li23] plugs the 10-source non-malleable extractor of Chattopadhyay and Zuckerman into Lemma 4.2.
We plug in the extractor of `NMExt/Theorem20.lean` (thesis Theorem 11.2.20): 8 sources in `F_p`
and one in `F_p²`. A source `x = (x_1, …, x_10)` has 10 blocks of `m` bits; block `i` with the
advice `α` appended is encoded injectively into `F_p`, where `p` is a prime with
`2^{m+a} ≤ p`; blocks 9 and 10 together form the source in `F_p²`:
`E(x, α) = nmExt(enc(x_1 ∘ α), …, enc(x_8 ∘ α), (enc(x_9 ∘ α), enc(x_10 ∘ α)))`.
Since `α ≠ α'`, the tampered first block `g_1(y) ∘ α'` differs from `y ∘ α`: the tampering
function of the first source has no fixed points, which is the hypothesis of Theorem 11.2.20.

`extHyp_E10` turns Theorem 11.2.20 into the hypothesis `ExtHyp` of Lemma 4.2.
-/
import Pseudorandom.AdvCB.Lemma42
import Pseudorandom.NMExt.Theorem20Asym

open Finset

namespace AdvCB

open NMExt

section Enc

variable {m a : ℕ}

/-- Bit strings. -/
abbrev Bits (k : ℕ) := Fin k → Bool

/-- A bit string read in binary (bit `i` has weight `2^i`), as a number below `2^L`. -/
def binNat {L : ℕ} (x : Bits L) : ℕ := (finFunctionFinEquiv fun i => finTwoEquiv.symm (x i)).val

lemma binNat_lt {L : ℕ} (x : Bits L) : binNat x < 2 ^ L :=
  (finFunctionFinEquiv fun i => finTwoEquiv.symm (x i)).isLt

lemma binNat_injective {L : ℕ} : Function.Injective (binNat (L := L)) := by
  intro x y h
  have := finFunctionFinEquiv.injective (Fin.ext h)
  funext i
  exact finTwoEquiv.symm.injective (congrFun this i)

/-- An injective encoding of `m + a` bits into `F_p` (injective when `2^{m+a} ≤ p`): the number
whose binary digits are those of `y`, followed by those of `α`. -/
@[irreducible] def encB (p : ℕ+) (y : Bits m × Bits a) : ZMod p :=
  ((binNat y.1 + 2 ^ m * binNat y.2 : ℕ) : ZMod p)

lemma card_bits_prod : Fintype.card (Bits m × Bits a) = 2 ^ (m + a) := by
  simp [Fintype.card_fun, pow_add]

lemma encB_lt (y : Bits m × Bits a) : binNat y.1 + 2 ^ m * binNat y.2 < 2 ^ (m + a) := by
  have h1 := binNat_lt y.1
  have h2 := binNat_lt y.2
  have : 2 ^ m * binNat y.2 + 2 ^ m ≤ 2 ^ m * 2 ^ a := by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ h2
  rw [pow_add]; omega

lemma encB_injective {p : ℕ+} (hp : 2 ^ (m + a) ≤ (p : ℕ)) :
    Function.Injective (encB (m := m) (a := a) p) := by
  intro y z h
  unfold encB at h
  have h' := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt ((encB_lt y).trans_le hp),
    ZMod.val_natCast_of_lt ((encB_lt z).trans_le hp)] at h'
  have hpos : 0 < 2 ^ m := by positivity
  have hy1 := binNat_lt y.1
  have hz1 := binNat_lt z.1
  have e1 : binNat y.1 = binNat z.1 := by
    have := congrArg (· % 2 ^ m) h'
    simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hy1, Nat.mod_eq_of_lt hz1] using this
  have e2 : binNat y.2 = binNat z.2 := by
    rw [e1] at h'; exact Nat.eq_of_mul_eq_mul_left hpos (Nat.add_left_cancel h')
  exact Prod.ext (binNat_injective e1) (binNat_injective e2)

variable (p M : ℕ+) [Fact (p : ℕ).Prime]

/-- The extractor of Theorem 11.2.20 applied to 10 blocks of `m` bits with the advice `α`. -/
noncomputable def E10 (x : Fin 10 → Bits m) (α : Bits a) : ZMod M :=
  nmExt p M (fun i : Fin 8 => encB p (x i.castSucc.castSucc, α))
    (encB p (x (Fin.last 8).castSucc, α), encB p (x (Fin.last 9), α))

/-- The ten blocks with the advice appended, as the input of `nmExt`. -/
noncomputable def Φ10 (α : Bits a) (x : Fin 10 → Bits m) : (Fin 8 → ZMod p) × (ZMod p × ZMod p) :=
  (fun i => encB p (x i.castSucc.castSucc, α), (encB p (x (Fin.last 8).castSucc, α),
    encB p (x (Fin.last 9), α)))

lemma E10_eq (α : Bits a) (x : Fin 10 → Bits m) : E10 p M x α = nmExt p M (Φ10 p α x).1 (Φ10 p α x).2 :=
  rfl

lemma Φ10_injective (hp : 2 ^ (m + a) ≤ (p : ℕ)) (α : Bits a) :
    Function.Injective (Φ10 (m := m) p α) := by
  intro x z h
  have he := encB_injective (m := m) (a := a) hp
  simp only [Φ10, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  funext j
  induction j using Fin.lastCases with
  | last => exact (Prod.mk.injEq _ _ _ _ ▸ he h3).1
  | cast j =>
    induction j using Fin.lastCases with
    | last => exact (Prod.mk.injEq _ _ _ _ ▸ he h2).1
    | cast i => exact (Prod.mk.injEq _ _ _ _ ▸ he (congrFun h1 i)).1

/-- The sets of the encoded sources. -/
noncomputable def S8 (α : Bits a) (S : Fin 10 → Finset (Bits m)) : Fin 8 → Finset (ZMod p) :=
  fun i => (S i.castSucc.castSucc).image fun y => encB p (y, α)

noncomputable def S9 (α : Bits a) (S : Fin 10 → Finset (Bits m)) : Finset (ZMod p × ZMod p) :=
  (S (Fin.last 8).castSucc ×ˢ S (Fin.last 9)).image fun yz => (encB p (yz.1, α), encB p (yz.2, α))

/-- Sums over the ten blocks are sums over the encoded sources. -/
lemma sum_Φ10 (hp : 2 ^ (m + a) ≤ (p : ℕ)) (α : Bits a) (S : Fin 10 → Finset (Bits m))
    (F : (Fin 8 → ZMod p) × (ZMod p × ZMod p) → ℝ) :
    ∑ x ∈ Fintype.piFinset S, F (Φ10 p α x) =
      ∑ x' ∈ Fintype.piFinset (S8 p α S), ∑ y ∈ S9 p α S, F (x', y) := by
  classical
  have he := encB_injective (m := m) (a := a) hp
  have hα : Function.Injective fun y : Bits m => encB p (y, α) := fun y z h =>
    (Prod.mk.injEq _ _ _ _ ▸ he h).1
  have hsub : (Fintype.piFinset S).image (Φ10 p α) ⊆ Fintype.piFinset (S8 p α S) ×ˢ S9 p α S := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hz
    rw [Fintype.mem_piFinset] at hx
    refine mem_product.2 ⟨Fintype.mem_piFinset.2 fun i => mem_image_of_mem _ (hx _), ?_⟩
    have hm : (x (Fin.last 8).castSucc, x (Fin.last 9)) ∈
        S (Fin.last 8).castSucc ×ˢ S (Fin.last 9) := mem_product.2 ⟨hx _, hx _⟩
    exact mem_image_of_mem (fun yz : Bits m × Bits m => (encB p (yz.1, α), encB p (yz.2, α))) hm
  have hcard : #(Fintype.piFinset (S8 p α S) ×ˢ S9 p α S) ≤
      #((Fintype.piFinset S).image (Φ10 p α)) := by
    rw [card_image_of_injective _ (Φ10_injective p hp α), card_product, Fintype.card_piFinset,
      Fintype.card_piFinset, Fin.prod_univ_castSucc (n := 9), Fin.prod_univ_castSucc (n := 8)]
    simp only [S8, S9]
    rw [card_image_of_injective _ (fun y z h => by
      simp only [Prod.mk.injEq] at h; exact Prod.ext (hα h.1) (hα h.2)), card_product]
    simp_rw [card_image_of_injective _ hα]
    rw [mul_assoc]
  calc ∑ x ∈ Fintype.piFinset S, F (Φ10 p α x) =
        ∑ z ∈ (Fintype.piFinset S).image (Φ10 p α), F z :=
        (sum_image fun x _ z _ h => Φ10_injective p hp α h).symm
    _ = ∑ z ∈ Fintype.piFinset (S8 p α S) ×ˢ S9 p α S, F z := by
        rw [eq_of_subset_of_card_le hsub hcard]
    _ = _ := sum_product _ _ _

/-- Theorem 11.2.20 for one prime `p` gives the hypothesis of Lemma 4.2 for `E10`, with
`s = p^{1-δ}` and `ε' = M p^{-δ}`. -/
theorem extHyp_E10 {δ : ℝ} (hp : 2 ^ (m + a) ≤ (p : ℕ))
    (H20 : ∀ (S : Fin 8 → Finset (ZMod p)) (S9 : Finset (ZMod p × ZMod p))
      (f : Fin 8 → ZMod p → ZMod p) (f9 : ZMod p × ZMod p → ZMod p × ZMod p),
      (∀ x ∈ S 0, f 0 x ≠ x) → (∀ i, (p : ℝ) ^ (1 - δ) ≤ #(S i)) →
      (p : ℝ) ^ (2 - 2 * δ) ≤ #S9 →
      (1 / 2 : ℝ) * ∑ z : ZMod M, ∑ z' : ZMod M,
        |(∑ x ∈ Fintype.piFinset S, ∑ y ∈ S9,
            if nmExt p M x y = z ∧ nmExt p M (fun i => f i (x i)) (f9 y) = z' then
              1 / ((#(Fintype.piFinset S) : ℝ) * #S9) else 0) -
          1 / (M : ℝ) * ∑ x ∈ Fintype.piFinset S, ∑ y ∈ S9,
            if nmExt p M (fun i => f i (x i)) (f9 y) = z' then
              1 / ((#(Fintype.piFinset S) : ℝ) * #S9) else 0| ≤ M * (p : ℝ) ^ (-δ)) :
    ExtHyp (E10 (m := m) (a := a) p M) ((p : ℝ) ^ (1 - δ)) (M * (p : ℝ) ^ (-δ)) := by
  classical
  intro S hS g α α' hαα'
  have he := encB_injective (m := m) (a := a) hp
  have hα : Function.Injective fun y : Bits m => encB p (y, α) := fun y z h =>
    (Prod.mk.injEq _ _ _ _ ▸ he h).1
  set dec : ZMod p → Bits m := Function.invFun fun y : Bits m => encB p (y, α)
  have hdec : ∀ y, dec (encB p (y, α)) = y := Function.leftInverse_invFun hα
  set f8 : Fin 8 → ZMod p → ZMod p := fun i u => encB p (g i.castSucc.castSucc (dec u), α')
  set f9 : ZMod p × ZMod p → ZMod p × ZMod p := fun uv =>
    (encB p (g (Fin.last 8).castSucc (dec uv.1), α'), encB p (g (Fin.last 9) (dec uv.2), α'))
  have hΦg : ∀ x : Fin 10 → Bits m, Φ10 p α' (fun i => g i (x i)) =
      ((fun i => f8 i ((Φ10 p α x).1 i)), f9 (Φ10 p α x).2) := by
    intro x; simp only [Φ10, f8, f9, hdec]
  -- the hypotheses of Theorem 11.2.20
  have hfix : ∀ u ∈ S8 p α S 0, f8 0 u ≠ u := by
    intro u hu
    obtain ⟨y, -, rfl⟩ := mem_image.1 hu
    simp only [f8, hdec]
    intro h
    exact hαα' (Prod.mk.injEq _ _ _ _ ▸ he h).2.symm
  have hsz : ∀ i, (p : ℝ) ^ (1 - δ) ≤ #(S8 p α S i) := fun i => by
    rw [S8, card_image_of_injective _ hα]; exact hS _
  have hpair : Function.Injective fun yz : Bits m × Bits m => (encB p (yz.1, α), encB p (yz.2, α)) :=
    fun y z h => by simp only [Prod.mk.injEq] at h; exact Prod.ext (hα h.1) (hα h.2)
  have hp0 : (0 : ℝ) < p := by exact_mod_cast p.pos
  have hsz9 : (p : ℝ) ^ (2 - 2 * δ) ≤ #(S9 p α S) := by
    rw [S9, card_image_of_injective _ hpair, card_product, Nat.cast_mul,
      show 2 - 2 * δ = (1 - δ) + (1 - δ) by ring, Real.rpow_add hp0]
    exact mul_le_mul (hS _) (hS _) (by positivity) (Nat.cast_nonneg _)
  have H := H20 (S8 p α S) (S9 p α S) f8 f9 hfix hsz hsz9
  -- the transfer
  set N : ℝ := (#(Fintype.piFinset (S8 p α S)) : ℝ) * #(S9 p α S) with hN_def
  have hN : (#(Fintype.piFinset S) : ℝ) = N := by
    have := sum_Φ10 p hp α S (fun _ => (1 : ℝ))
    simp only [sum_const, nsmul_eq_mul, mul_one] at this
    rw [this, hN_def]
  have hSne : ∀ i, (S i).Nonempty := fun i => by
    rw [← card_pos]; exact_mod_cast (Real.rpow_pos_of_pos hp0 _).trans_le (hS i)
  have hNpos : 0 < N := by
    rw [← hN]; exact_mod_cast (Fintype.piFinset_nonempty.2 hSne).card_pos
  have hc : ∀ (Q : ZMod M → ZMod M → Prop) [∀ u v, Decidable (Q u v)],
      (#((Fintype.piFinset S).filter fun y => Q (E10 p M y α) (E10 p M (fun i => g i (y i)) α')) : ℝ) =
        N * ∑ x ∈ Fintype.piFinset (S8 p α S), ∑ y ∈ S9 p α S,
          if Q (nmExt p M x y) (nmExt p M (fun i => f8 i (x i)) (f9 y)) then 1 / N else 0 := by
    intro Q _
    rw [card_filter, Nat.cast_sum]
    have h1 := sum_Φ10 p hp α S (fun z => if Q (nmExt p M z.1 z.2)
      (nmExt p M (fun i => f8 i (z.1 i)) (f9 z.2)) then (1 : ℝ) else 0)
    simp only at h1
    rw [show (∑ x ∈ Fintype.piFinset S, ((if Q (E10 p M x α) (E10 p M (fun i => g i (x i)) α')
        then 1 else 0 : ℕ) : ℝ)) = ∑ x ∈ Fintype.piFinset S, (if Q (nmExt p M (Φ10 p α x).1
          (Φ10 p α x).2) (nmExt p M (fun i => f8 i ((Φ10 p α x).1 i)) (f9 (Φ10 p α x).2))
          then (1 : ℝ) else 0) from sum_congr rfl fun x _ => by
            rw [E10_eq, E10_eq, hΦg]; split_ifs <;> simp, h1, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun y _ => ?_
    split_ifs
    · field_simp
    · simp
  have hcard : Fintype.card (ZMod M) = (M : ℕ) := ZMod.card M
  simp only [hcard]
  calc _ = ∑ o : ZMod M, ∑ o' : ZMod M, N * |(∑ x ∈ Fintype.piFinset (S8 p α S), ∑ y ∈ S9 p α S,
          if nmExt p M x y = o ∧ nmExt p M (fun i => f8 i (x i)) (f9 y) = o' then 1 / N else 0) -
        1 / (M : ℝ) * ∑ x ∈ Fintype.piFinset (S8 p α S), ∑ y ∈ S9 p α S,
          if nmExt p M (fun i => f8 i (x i)) (f9 y) = o' then 1 / N else 0| := by
        refine sum_congr rfl fun o _ => sum_congr rfl fun o' _ => ?_
        rw [hc (fun u v => (u, v) = (o, o')), hc (fun _ v => v = o'),
          show ∀ A B : ℝ, N * A - 1 / (M : ℝ) * (N * B) = N * (A - 1 / (M : ℝ) * B) from
            fun A B => by ring, abs_mul, abs_of_pos hNpos]
        simp only [Prod.mk.injEq]
    _ = N * ∑ o : ZMod M, ∑ o' : ZMod M, |(∑ x ∈ Fintype.piFinset (S8 p α S), ∑ y ∈ S9 p α S,
          if nmExt p M x y = o ∧ nmExt p M (fun i => f8 i (x i)) (f9 y) = o' then 1 / N else 0) -
        1 / (M : ℝ) * ∑ x ∈ Fintype.piFinset (S8 p α S), ∑ y ∈ S9 p α S,
          if nmExt p M (fun i => f8 i (x i)) (f9 y) = o' then 1 / N else 0| := by
        rw [mul_sum]; simp_rw [mul_sum]
    _ ≤ N * (2 * (M * (p : ℝ) ^ (-δ))) := by
        refine mul_le_mul_of_nonneg_left ?_ hNpos.le
        rw [hN_def] at H ⊢
        linarith
    _ = _ := by rw [hN]; ring

end Enc

section Arith

set_option maxRecDepth 100000
set_option linter.constructorNameAsVariable false

/-- The arithmetic of Theorem 4.4, in terms of `A = 2^m` and `e = 2^{-βm}`: the error of
`lemma42` with `h = e³/A`, `θ = e`, `r = A^{10} e^3`, `D = A^{10} w^{10}/r`, `η = 4D/(Mθ)`, where
`2^{6βm} ≤ w ≤ 2^{6βm+1}`, `2^{67βm-1} ≤ M`, `M p^{-δ} ≤ 2^{-73βm}`. -/
lemma arith44 {A e L w M Pd Ps : ℝ} (hA : 1 ≤ A) (he0 : 0 < e) (he : e ≤ 1 / 2 ^ 15)
    (hL : A ^ 10 * e / 2 ≤ L) (hw1 : 1 ≤ w * e ^ 6) (hw2 : w * e ^ 6 ≤ 2)
    (hM : 1 ≤ 2 * (M * e ^ 67)) (hPd0 : 0 ≤ Pd) (hMP : M * Pd ≤ e ^ 73) (hPs : Ps ≤ 2 * A * e ^ 4) :
    Ps * A ^ 9 ≤ A ^ 10 * e ^ 3 ∧
    10 * (A * (e ^ 3 / A * L) / e) + 10 * (1 / (e ^ 3 / A * w)) * A ^ 9 +
      ((4 * (A ^ 10 * w ^ 10 / (A ^ 10 * e ^ 3)) / (M * e) +
        8 * (A ^ 10 * w ^ 10 / (A ^ 10 * e ^ 3)) * (M * Pd)) * L + A ^ 10 * e ^ 3) ≤ e * L := by
  have hA0 : 0 < A := by linarith
  have he1 : e ≤ 1 := he.trans (by norm_num)
  have he2 : 2 * e ≤ 1 := by linarith [show (1 : ℝ) / 2 ^ 15 ≤ 1 / 2 by norm_num]
  set X := w * e ^ 6 with hX
  set Y := M * e ^ 67 with hY
  have hw : w = X / e ^ 6 := by rw [hX]; field_simp
  have hMeq : M = Y / e ^ 67 := by rw [hY]; field_simp
  have hX0 : 0 < X := by linarith
  have hY0 : 0 < Y := by linarith
  have hL0 : 0 < L := lt_of_lt_of_le (by positivity) hL
  constructor
  · calc Ps * A ^ 9 ≤ 2 * A * e ^ 4 * A ^ 9 := mul_le_mul_of_nonneg_right hPs (by positivity)
      _ = A ^ 10 * e ^ 3 * (2 * e) := by ring
      _ ≤ A ^ 10 * e ^ 3 * 1 := mul_le_mul_of_nonneg_left he2 (by positivity)
      _ = _ := mul_one _
  · have t1 : 10 * (A * (e ^ 3 / A * L) / e) = 10 * e ^ 2 * L := by first | (field_simp; done) | (field_simp; ring)
    have t2 : 10 * (1 / (e ^ 3 / A * w)) * A ^ 9 ≤ 20 * e ^ 2 * L := by
      have h1 : 10 * (1 / (e ^ 3 / A * w)) * A ^ 9 = 20 * e ^ 2 * (A ^ 10 * e / 2) * (1 / X) := by
        rw [hw]; first | (field_simp; done) | (field_simp; ring)
      rw [h1]
      calc 20 * e ^ 2 * (A ^ 10 * e / 2) * (1 / X) ≤ 20 * e ^ 2 * (A ^ 10 * e / 2) * 1 :=
            mul_le_mul_of_nonneg_left ((div_le_one hX0).2 hw1) (by positivity)
        _ ≤ 20 * e ^ 2 * L := by rw [mul_one]; exact mul_le_mul_of_nonneg_left hL (by positivity)
    have hX10 : X ^ 10 ≤ 2 ^ 10 := pow_le_pow_left₀ hX0.le hw2 10
    have t3 : 4 * (A ^ 10 * w ^ 10 / (A ^ 10 * e ^ 3)) / (M * e) ≤ 2 ^ 13 * e ^ 3 := by
      have h1 : 4 * (A ^ 10 * w ^ 10 / (A ^ 10 * e ^ 3)) / (M * e) = e ^ 3 * (4 * X ^ 10 / Y) := by
        rw [hw, hMeq]; first | (field_simp; done) | (field_simp; ring)
      rw [h1, mul_comm (2 ^ 13 : ℝ)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [div_le_iff₀ hY0]; nlinarith
    have t4 : 8 * (A ^ 10 * w ^ 10 / (A ^ 10 * e ^ 3)) * (M * Pd) ≤ 2 ^ 13 * e ^ 10 := by
      have h1 : 8 * (A ^ 10 * w ^ 10 / (A ^ 10 * e ^ 3)) * (M * Pd) =
          8 * X ^ 10 * ((M * Pd) / e ^ 63) := by
        rw [hw]; first | (field_simp; done) | (field_simp; ring)
      have h2 : (M * Pd) / e ^ 63 ≤ e ^ 10 := by
        rw [div_le_iff₀ (by positivity)]; calc M * Pd ≤ e ^ 73 := hMP
          _ = e ^ 10 * e ^ 63 := by ring
      rw [h1]
      have hM0 : 0 < M := by rw [hMeq]; positivity
      calc 8 * X ^ 10 * ((M * Pd) / e ^ 63) ≤ 8 * 2 ^ 10 * e ^ 10 :=
            mul_le_mul (by linarith) h2 (by positivity) (by positivity)
        _ = 2 ^ 13 * e ^ 10 := by norm_num
    have t5 : A ^ 10 * e ^ 3 ≤ 2 * e ^ 2 * L := by
      calc A ^ 10 * e ^ 3 = 2 * e ^ 2 * (A ^ 10 * e / 2) := by ring
        _ ≤ 2 * e ^ 2 * L := mul_le_mul_of_nonneg_left hL (by positivity)
    have he10 : e ^ 10 ≤ e ^ 3 := pow_le_pow_of_le_one he0.le he1 (by norm_num)
    have hsmall : 32 * e ^ 2 + 2 ^ 13 * e ^ 3 + 2 ^ 13 * e ^ 10 ≤ e := by
      have h1 : 2 ^ 14 * e ≤ 1 / 2 := by
        calc (2 : ℝ) ^ 14 * e ≤ 2 ^ 14 * (1 / 2 ^ 15) := mul_le_mul_of_nonneg_left he (by norm_num)
          _ = 1 / 2 := by norm_num
      have h2 : 33 * e ≤ 1 := by nlinarith
      have h3 : e ^ 3 = e * e ^ 2 := by ring
      nlinarith [pow_pos he0 2, pow_pos he0 3]
    have hsum := add_le_add (add_le_add (le_of_eq t1) t2)
      (add_le_add (mul_le_mul_of_nonneg_right (add_le_add t3 t4) hL0.le) t5)
    calc _ ≤ 10 * e ^ 2 * L + 20 * e ^ 2 * L + ((2 ^ 13 * e ^ 3 + 2 ^ 13 * e ^ 10) * L +
          2 * e ^ 2 * L) := hsum
      _ = (32 * e ^ 2 + 2 ^ 13 * e ^ 3 + 2 ^ 13 * e ^ 10) * L := by ring
      _ ≤ e * L := mul_le_mul_of_nonneg_right hsmall hL0.le

end Arith

section Construction

lemma exists_prime_window (q : ℕ) : ∃ p, p.Prime ∧ 2 ^ q < p ∧ p ≤ 2 ^ (q + 1) := by
  obtain ⟨p, hp, h1, h2⟩ := Nat.exists_prime_lt_and_le_two_mul (2 ^ q) (by positivity)
  exact ⟨p, hp, h1, by rw [pow_succ]; linarith⟩

/-- The least prime in `(2^q, 2^{q+1}]` (Bertrand's postulate). -/
noncomputable def prW (q : ℕ) : ℕ+ :=
  ⟨Nat.find (exists_prime_window q), (Nat.find_spec (exists_prime_window q)).1.pos⟩

instance prW_fact (q : ℕ) : Fact ((prW q : ℕ).Prime) := ⟨(Nat.find_spec (exists_prime_window q)).1⟩

lemma prW_lt (q : ℕ) : 2 ^ q < (prW q : ℕ) := (Nat.find_spec (exists_prime_window q)).2.1

lemma prW_le (q : ℕ) : (prW q : ℕ) ≤ 2 ^ (q + 1) := (Nat.find_spec (exists_prime_window q)).2.2

/-- `2^μ` as a positive natural number (the output size of the extractor). -/
def pow2 (μ : ℕ) : ℕ+ := ⟨2 ^ μ, by positivity⟩

lemma card_bits (m : ℕ) : Fintype.card (Bits m) = 2 ^ m := by simp [Fintype.card_fun]

/-- The output written as an `m`-bit string: the binary digits of its value (the first `m` of
them), injective when `μ ≤ m`. -/
@[irreducible] def embB (m μ : ℕ) (u : ZMod (pow2 μ)) : Bits m :=
  fun j => finTwoEquiv ((finFunctionFinEquiv.symm
    (⟨u.val % 2 ^ m, Nat.mod_lt _ (by positivity)⟩ : Fin (2 ^ m))) j)

lemma embB_injective {m μ : ℕ} (hμ : μ ≤ m) : Function.Injective (embB m μ) := by
  have hlt : ∀ u : ZMod (pow2 μ), u.val < 2 ^ m := fun u =>
    (ZMod.val_lt u).trans_le (by simp only [pow2, PNat.mk_coe]; exact Nat.pow_le_pow_right (by norm_num) hμ)
  intro u v h
  unfold embB at h
  have : (finFunctionFinEquiv.symm (⟨u.val % 2 ^ m, Nat.mod_lt _ (by positivity)⟩ : Fin (2 ^ m))) =
      finFunctionFinEquiv.symm (⟨v.val % 2 ^ m, Nat.mod_lt _ (by positivity)⟩ : Fin (2 ^ m)) := by
    funext j; exact finTwoEquiv.injective (congrFun h j)
  have := congrArg Fin.val (finFunctionFinEquiv.symm.injective this)
  simp only [Nat.mod_eq_of_lt (hlt u), Nat.mod_eq_of_lt (hlt v)] at this
  exact ZMod.val_injective _ this

/-- The non-malleable somewhere condenser with advice of [Li23, Theorem 4.4], with our extractor:
ten blocks of `m` bits, advice of `a` bits, output of `μ` bits padded to `m` bits, eleven rows. -/
noncomputable def advSRcond (m a μ : ℕ) : (Fin 10 → Bits m) → Bits a → Fin 11 → Bits m :=
  cond (E10 (prW (m + a)) (pow2 μ)) (embB m μ)

end Construction

section Main

set_option maxRecDepth 100000
set_option linter.constructorNameAsVariable false

/-- **[Li23, Theorem 4.4]**: there is `β > 0` such that for all large `m` and every advice length
`a ≤ βm`, `advSRcond m a ⌊67βm⌋` is a `(10m - βm, βm, 2^{-βm})` non-malleable somewhere condenser
with advice (input `10m` bits, eleven rows of `m` bits). -/
theorem theorem_4_4 : ∃ β : ℝ, 0 < β ∧ ∃ m₀ : ℕ, ∀ m a : ℕ, m₀ ≤ m → (a : ℝ) ≤ β * m →
    IsNMSCond (advSRcond m a ⌊67 * (β * m)⌋₊) (10 * m - β * m) ((2 : ℝ) ^ (-(β * m)))
      ((2 : ℝ) ^ (-(β * m))) := by
  obtain ⟨δ0, hδ0, p₀, H⟩ := theorem_11_2_20
  set δ := min δ0 1 with hδ_def
  have hδ : 0 < δ := lt_min hδ0 one_pos
  have hδ1 : δ ≤ 1 := min_le_right _ _
  have hδδ0 : δ ≤ δ0 := min_le_left _ _
  set β := δ / 140 with hβ_def
  have hβ : 0 < β := by positivity
  refine ⟨β, hβ, max p₀ (⌈15 / β⌉₊ + 1), fun m a hm ha => ?_⟩
  have hmp : p₀ ≤ m := le_of_max_le_left hm
  have hm15 : 15 ≤ β * m := by
    have h1 : ⌈15 / β⌉₊ + 1 ≤ m := le_of_max_le_right hm
    have h2 : 15 / β ≤ m := (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_succ _).trans h1)
    rwa [div_le_iff₀ hβ, mul_comm] at h2
  set u : ℝ := β * m with hu_def
  have hu0 : 0 ≤ u := by linarith
  set q := m + a
  set p := prW q
  set μ := ⌊67 * u⌋₊
  set M := pow2 μ
  set P : ℝ := (p : ℝ) with hP_def
  have two_add : ∀ x y : ℝ, (2 : ℝ) ^ x * (2 : ℝ) ^ y = (2 : ℝ) ^ (x + y) := fun x y =>
    (Real.rpow_add two_pos x y).symm
  have two_pow : ∀ (x : ℝ) (n : ℕ), ((2 : ℝ) ^ x) ^ n = (2 : ℝ) ^ (x * n) := fun x n => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  have two_mono : ∀ x y : ℝ, x ≤ y → (2 : ℝ) ^ x ≤ (2 : ℝ) ^ y := fun x y h =>
    Real.rpow_le_rpow_of_exponent_le (by norm_num) h
  have two_nat : ∀ n : ℕ, ((2 ^ n : ℕ) : ℝ) = (2 : ℝ) ^ (n : ℝ) := fun n => by
    push_cast; rw [Real.rpow_natCast]
  set A : ℝ := (2 : ℝ) ^ (m : ℝ) with hA_def
  set e : ℝ := (2 : ℝ) ^ (-u) with he_def
  have hcardB : (Fintype.card (Bits m) : ℝ) = A := by rw [card_bits, two_nat]
  have hA1 : 1 ≤ A := Real.one_le_rpow (by norm_num) (Nat.cast_nonneg _)
  have he0 : 0 < e := by positivity
  have he : e ≤ 1 / 2 ^ 15 := by
    rw [show (1 : ℝ) / 2 ^ 15 = (2 : ℝ) ^ (-(15 : ℝ)) by
      rw [Real.rpow_neg (by norm_num)]; norm_num]
    exact two_mono _ _ (by linarith)
  have hδm : δ * m = 140 * u := by rw [hu_def, hβ_def]; ring
  -- the output length `μ`
  have hμ1 : 67 * u - 1 ≤ μ := by have := Nat.lt_floor_add_one (67 * u); linarith
  have hμ2 : (μ : ℝ) ≤ 67 * u := Nat.floor_le (by positivity)
  have hμm : μ ≤ m := by
    have : (μ : ℝ) ≤ m := hμ2.trans (by
      have : δ * m ≤ m := by nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
      linarith)
    exact_mod_cast this
  have hMr : ((M : ℕ) : ℝ) = (2 : ℝ) ^ (μ : ℝ) := by simp only [M, pow2, PNat.mk_coe]; rw [two_nat]
  -- `w = 2^W`
  set W := ⌈6 * u⌉₊
  set w : ℕ := 2 ^ W
  have hW1 : 6 * u ≤ W := Nat.le_ceil _
  have hW2 : (W : ℝ) ≤ 6 * u + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hwr : (w : ℝ) = (2 : ℝ) ^ (W : ℝ) := two_nat W
  -- the prime `p`
  have hp1 : 2 ^ (m + a) ≤ (p : ℕ) := (prW_lt q).le
  have hP1 : (2 : ℝ) ^ ((m : ℝ) + a) ≤ P := by
    rw [← Nat.cast_add, ← two_nat]; exact Nat.cast_le.2 hp1
  have hP2 : P ≤ (2 : ℝ) ^ ((m : ℝ) + a + 1) := by
    rw [show (m : ℝ) + a + 1 = ((m + a + 1 : ℕ) : ℝ) by push_cast; ring, ← two_nat]
    exact Nat.cast_le.2 (prW_le q)
  have hP0 : 0 < P := lt_of_lt_of_le (by positivity) hP1
  have hpp₀ : p₀ ≤ (p : ℕ) := by
    refine hmp.trans (le_trans ?_ hp1)
    exact (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  -- the extractor hypothesis of Lemma 4.2
  have hP1' : (1 : ℝ) ≤ P := le_trans (Real.one_le_rpow (by norm_num) (by positivity)) hP1
  have hE := extHyp_E10 p M (m := m) (a := a) (δ := δ) hp1
    (fun S S9 f f9 hfix hS hS9 => (H p M hpp₀ S S9 f f9 hfix
      (fun i => (Real.rpow_le_rpow_of_exponent_le hP1' (by linarith)).trans (hS i))
      ((Real.rpow_le_rpow_of_exponent_le hP1' (by linarith)).trans hS9)).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hP1' (by linarith))
        (by positivity)))
  -- the parameters of Lemma 4.2
  set Pd : ℝ := P ^ (-δ) with hPd_def
  have hPd0 : 0 ≤ Pd := by positivity
  have hPdle : Pd ≤ (2 : ℝ) ^ (-(140 * u)) := by
    rw [hPd_def, ← hδm, show -(δ * m) = (m : ℝ) * (-δ) by ring, Real.rpow_mul (by norm_num)]
    exact Real.rpow_le_rpow_of_nonpos (by positivity)
      ((two_mono _ _ (by linarith [(Nat.cast_nonneg a : (0 : ℝ) ≤ a)])).trans hP1) (by linarith)
  have hMP : ((M : ℕ) : ℝ) * Pd ≤ e ^ 73 := by
    rw [hMr, he_def, two_pow]
    calc (2 : ℝ) ^ (μ : ℝ) * Pd ≤ (2 : ℝ) ^ (67 * u) * (2 : ℝ) ^ (-(140 * u)) :=
          mul_le_mul (two_mono _ _ hμ2) hPdle hPd0 (by positivity)
      _ = _ := by rw [two_add]; congr 1; push_cast; ring
  have hPs : P ^ (1 - δ) ≤ 2 * A * e ^ 4 := by
    rw [Real.rpow_sub hP0, Real.rpow_one, div_eq_mul_inv, ← Real.rpow_neg hP0.le]
    calc P * Pd ≤ (2 : ℝ) ^ ((m : ℝ) + a + 1) * (2 : ℝ) ^ (-(140 * u)) :=
          mul_le_mul hP2 hPdle hPd0 (by positivity)
      _ = (2 : ℝ) ^ ((1 : ℝ) + m + (a - 140 * u)) := by rw [two_add]; congr 1; ring
      _ ≤ (2 : ℝ) ^ ((1 : ℝ) + m + (-u * 4)) := two_mono _ _ (by linarith)
      _ = 2 * A * e ^ 4 := by
          rw [he_def, two_pow, ← two_add, ← two_add, Real.rpow_one, hA_def]
          congr 2
  have hM : 1 ≤ 2 * (((M : ℕ) : ℝ) * e ^ 67) := by
    rw [hMr, he_def, two_pow, two_add]
    calc (1 : ℝ) = 2 * (2 : ℝ) ^ (-1 : ℝ) := by rw [Real.rpow_neg_one]; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left (two_mono _ _ (by push_cast; linarith)) (by norm_num)
  have hw1 : 1 ≤ (w : ℝ) * e ^ 6 := by
    rw [hwr, he_def, two_pow, two_add]
    exact Real.one_le_rpow (by norm_num) (by push_cast; linarith)
  have hw2 : (w : ℝ) * e ^ 6 ≤ 2 := by
    rw [hwr, he_def, two_pow, two_add]
    calc (2 : ℝ) ^ ((W : ℝ) + -u * ((6 : ℕ) : ℝ)) ≤ (2 : ℝ) ^ (1 : ℝ) :=
          two_mono _ _ (by push_cast; linarith)
      _ = 2 := Real.rpow_one 2
  set L0 : ℝ := A ^ 10 * e with hL0_def
  have hk : (2 : ℝ) ^ (10 * (m : ℝ) - β * m) = L0 := by
    rw [hL0_def, hA_def, he_def, two_pow, two_add]; congr 1; push_cast; ring
  have hL02 : 2 ≤ L0 := by
    rw [← hk]
    calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
      _ ≤ _ := two_mono _ _ (by
        have : β * m ≤ m := by
          rw [hβ_def]; nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
        have hm1 : (1 : ℝ) ≤ m := by nlinarith
        linarith)
  set l : ℕ+ := ⟨⌊L0⌋₊, Nat.floor_pos.2 (by linarith)⟩ with hl_def
  have hl1 : (l : ℝ) ≤ L0 := Nat.floor_le (by linarith)
  have hl2 : A ^ 10 * e / 2 ≤ (l : ℝ) := by
    have := Nat.sub_one_lt_floor L0
    show L0 / 2 ≤ (⌊L0⌋₊ : ℝ)
    linarith
  obtain ⟨hs, hε⟩ := arith44 hA1 he0 he hl2 hw1 hw2 hM hPd0 hMP hPs
  have hcardO : (Fintype.card (ZMod (M : ℕ)) : ℝ) = ((M : ℕ) : ℝ) := by rw [ZMod.card]
  refine lemma42 (embB_injective hμm) hE (by positivity) (?_ : 0 < 4 * (A ^ 10 * (w : ℝ) ^ 10 /
      (A ^ 10 * e ^ 3)) / (((M : ℕ) : ℝ) * e)) (?_ : 0 < A ^ 10 * e ^ 3) ?_
    (by positivity : 0 < w) (?_ : 0 < e ^ 3 / A) he0 ?_ l (by rw [hk]; exact hl1) ?_
  · have : (0 : ℝ) < ((M : ℕ) : ℝ) := by rw [hMr]; positivity
    positivity
  · positivity
  · rw [hcardB]; norm_num; exact hs
  · positivity
  · rw [hcardB, hcardO]
    have hM0 : (0 : ℝ) < ((M : ℕ) : ℝ) := by rw [hMr]; positivity
    have hw0 : (0 : ℝ) < (w : ℝ) := by positivity
    apply le_of_eq
    field_simp
  · rw [hcardB]; norm_num
    convert hε using 3 <;> norm_num

end Main

end AdvCB
