/-
# The pre-image sampler of the extractor (Theorem C.28(iii) and Theorem 2.8(iii))

The sampler follows the proof of Theorem C.28(iii) and of Theorem 2.8(iii), in the same order. On
input `w`:

1. pick `φ = (x₁, x̃₂, x₃, y₁, ỹ₂, y₃)` uniformly in `𝓡₁` (`x₁`, `y₁` begin with `1`), and compute
   `z = IP(x₁, y₁)` and `v = AdvCB(x₃, y₃, x₁ ‖ y₁ ‖ x̃₂ ‖ ỹ₂)`;
2. pick `x₄` and the other bits of `x₅` uniformly, and solve (C1) for `x₂^{(0)}`:
   `x₂^{(0)} = x̃₂ - Σ_{i ≥ 1} x₂^{(i)} z^i`;
3. pick `y₄` uniformly among the solutions of (C3), `IExt_ℓ(y₄, v) = w` (`solSet`);
4. pick the other bits of `y₅` uniformly, and solve (C2) for `y₂^{(0)}`.

The bits of `x₅` other than `x₂^{(0)}` are the `n₅` bits before the last `r` bits of `x`; in Lean
`shN5` counts them (the paper's `n₅` includes `x₂^{(0)}`).

`blkExt` is the function of Definitions C.27 and C.29 for any lengths, any correlation breaker
`cb` and any function `ie` in place of `IExt_ℓ(·, ·_{[d_ie]})`: `paperExt` and `paperExtFlat` are
instances (`paperExt_eq_blk`, in `Explicit/Algorithms.lean` and `PrimeFree`). `blkSamp_uniform`:
if the number of solutions `y₄` of (C3) is positive and does not depend on `v`, `w`, then the
output of the sampler is uniform on the pairs of Theorem 2.8(ii).

For the seeded extractor of `hashFam` (the Lean function for (L2), not Li's `IExt`), a formula does
step 3 without Gaussian elimination (`hashSamp_uniform`): `y₄ = (x₀, t)`, with `t` uniform, `w'` uniform among the `b`-bit strings
that begin with `w`, and `x₀ = w'/v* - Σ_i t_i u^{i+1}`, where the seed is `(u, v)` and
`v* = v` if `v ≠ 0`, `v* = 1` if `v = 0` (`hashSamp`).
-/
import CnmcLean.Explicit.PaperLayout
import CnmcLean.Explicit.SeededExt

open Finset

namespace Cnmc

namespace Explicit

/-! ### Strings -/

/-- The concatenation `u ‖ v`, as a string of length `N` (`N = a + b` in all uses). -/
def cat2 {a b : ℕ} (N : ℕ) (u : Bits a) (v : Bits b) : Bits N := fun i =>
  if h : i.val < a then u ⟨i.val, h⟩
  else if h2 : i.val - a < b then v ⟨i.val - a, h2⟩ else false

/-- The string `1 ‖ t` of length `m ≥ 1`. -/
def mkOne {m : ℕ} (t : Bits (m - 1)) : Bits m := fun i =>
  if h : i.val = 0 then true else t ⟨i.val - 1, by have := i.isLt; omega⟩

lemma seg_apply {m : ℕ} (u : Bits m) (a k : ℕ) (i : Fin k) :
    seg u a k i = if h : a + i.val < m then u ⟨a + i.val, h⟩ else false := rfl

lemma cat2_apply_lt {a b N : ℕ} (u : Bits a) (v : Bits b) (i : Fin N) (h : i.val < a) :
    cat2 N u v i = u ⟨i.val, h⟩ := dif_pos h

lemma cat2_apply_ge {a b N : ℕ} (u : Bits a) (v : Bits b) (i : Fin N) (h : a ≤ i.val)
    (h2 : i.val - a < b) : cat2 N u v i = v ⟨i.val - a, h2⟩ := by
  unfold cat2; rw [dif_neg (by omega), dif_pos h2]

/-- A block that lies inside `u`. -/
lemma seg_cat2_left {a b N : ℕ} (hN : N = a + b) (u : Bits a) (v : Bits b) {c d : ℕ}
    (h : c + d ≤ a) : seg (cat2 N u v) c d = seg u c d := by
  funext i
  have hi := i.isLt
  rw [seg_apply, seg_apply, dif_pos (by omega), dif_pos (by omega), cat2_apply_lt _ _ _ (by simp; omega)]

/-- A block that lies inside `v`. -/
lemma seg_cat2_right {a b N : ℕ} (hN : N = a + b) (u : Bits a) (v : Bits b) {c d : ℕ}
    (h1 : a ≤ c) (h2 : c + d ≤ N) : seg (cat2 N u v) c d = seg v (c - a) d := by
  funext i
  have hi := i.isLt
  rw [seg_apply, seg_apply, dif_pos (by omega), dif_pos (by omega),
    cat2_apply_ge _ _ _ (by simp; omega) (by simp; omega)]
  congr 1; ext; simp; omega

lemma seg_self {m : ℕ} (u : Bits m) : seg u 0 m = u := by
  funext i; rw [seg_apply, dif_pos (by omega)]; congr 1; ext; simp

lemma seg_cat2_fst {a b N : ℕ} (hN : N = a + b) (u : Bits a) (v : Bits b) :
    seg (cat2 N u v) 0 a = u := by
  rw [seg_cat2_left hN u v (by omega), seg_self]

lemma seg_cat2_snd {a b N : ℕ} (hN : N = a + b) (u : Bits a) (v : Bits b) :
    seg (cat2 N u v) a b = v := by
  rw [seg_cat2_right hN u v le_rfl (by omega), Nat.sub_self, seg_self]

/-- A block of a block. -/
lemma seg_seg {m : ℕ} (u : Bits m) (a b c d : ℕ) (h : c + d ≤ b) :
    seg (seg u a b) c d = seg u (a + c) d := by
  funext i
  have hi := i.isLt
  rw [seg_apply, seg_apply, dif_pos (by omega), seg_apply]
  simp only [Nat.add_assoc]

/-- A string is the concatenation of its two parts. -/
lemma cat2_seg {a b N : ℕ} (hN : N = a + b) (w : Bits N) : cat2 N (seg w 0 a) (seg w a b) = w := by
  funext i
  have hi := i.isLt
  by_cases h : i.val < a
  · rw [cat2_apply_lt _ _ _ h, seg_apply, dif_pos (by omega)]; congr 1; ext; simp
  · rw [cat2_apply_ge _ _ _ (by omega) (by omega), seg_apply, dif_pos (by omega)]
    congr 1; ext; simp; omega

lemma mkOne_firstOne {m : ℕ} (t : Bits (m - 1)) : FirstOne (mkOne t) := fun _ => dif_pos rfl

/-- A string that begins with `1` is `1 ‖ t`. -/
lemma mkOne_tail {m : ℕ} {u : Bits m} (hu : FirstOne u) :
    mkOne (fun j : Fin (m - 1) => u ⟨j.val + 1, by have := j.isLt; omega⟩) = u := by
  funext i
  unfold mkOne
  by_cases h : i.val = 0
  · rw [dif_pos h]; have := hu (by have := i.isLt; omega)
    rw [← this]; congr 1; ext; simp [h]
  · rw [dif_neg h]; show u _ = u i; congr 1; ext; simp only; omega

lemma mkOne_injective {m : ℕ} : Function.Injective (mkOne (m := m)) := by
  intro t t' h
  funext j
  have := congrFun h ⟨j.val + 1, by have := j.isLt; omega⟩
  simpa [mkOne] using this

lemma firstOne_cat2 {a b N : ℕ} (ha : 0 < a) (u : Bits a) (v : Bits b) (hu : FirstOne u) :
    FirstOne (cat2 N u v) := fun hN => by
  rw [cat2_apply_lt _ _ _ (by simpa using ha)]; exact hu ha

/-! ### The blocks `u^{(i)}` of a concatenation -/

/-- The block `u^{(0)}` of `u ‖ v`, `|v| = r`, is `v`. -/
lemma blockR_cat2_zero {a r N : ℕ} (hN : N = a + r) (u : Bits a) (v : Bits r) :
    blockR (cat2 N u v) r 0 = v := by
  funext t
  have ht := t.isLt
  unfold blockR
  rw [dif_pos (by omega), cat2_apply_ge _ _ _ (by simp; omega) (by simp; omega)]
  congr 1; ext; simp; omega

/-- The block `u^{(j+1)}` of `u ‖ v`, `|v| = r`, is the block `u^{(j)}` of `u`. -/
lemma blockR_cat2_succ {a r N : ℕ} (hN : N = a + r) (u : Bits a) (v : Bits r) (j : ℕ) :
    blockR (cat2 N u v) r (j + 1) = blockR u r j := by
  rw [blockR_succ r j hN, seg_cat2_fst hN]

/-- `Σ_{i ≥ 1} u^{(i)} z^i` for the string `u ‖ u^{(0)}`, written with the blocks of `u`. -/
def tailQ {m r : ℕ} {K : Type} [Field K] (eK : Bits r ≃ K) (u : Bits m) (z : K) : K :=
  ∑ i ∈ range (m ⌈/⌉ r), eK (blockR u r i) * z ^ (i + 1)

lemma ceilDiv_add {a r : ℕ} (hr : 0 < r) : (a + r) ⌈/⌉ r = a ⌈/⌉ r + 1 := by
  simp only [Nat.ceilDiv_eq_add_pred_div]
  rw [show a + r + r - 1 = (a + r - 1) + r by omega, Nat.add_div_right _ hr]

/-- `p_{u ‖ v}(z) = v + Σ_{i ≥ 1} u^{(i)} z^i`: the free coefficient is the last block. -/
lemma paperP_cat2 {a r N : ℕ} {K : Type} [Field K] (eK : Bits r ≃ K) (hr : 0 < r)
    (hN : N = a + r) (u : Bits a) (v : Bits r) (z : K) :
    paperP eK (cat2 N u v) z = eK v + tailQ eK u z := by
  unfold paperP tailQ
  rw [hN, ceilDiv_add hr, Finset.sum_range_succ']
  rw [← hN, blockR_cat2_zero hN, pow_zero, mul_one, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [blockR_cat2_succ hN]

/-! ### The extractor for any lengths, and its sampler -/

/-- The function of Definitions C.27 and C.29, for blocks of lengths `n₁, r, n₃, n₄`, a function
`cb` in place of `AdvCB` and a function `ie` in place of `IExt_ℓ(·, ·_{[d_ie]})`. -/
noncomputable def blkExt {n n1 r n3 n4 a l : ℕ} {L K V : Type} [Field L] [Field K]
    (eL : Bits n1 ≃ L) (eK : Bits r ≃ K) (cb : Bits n3 → Bits n3 → Bits a → V)
    (ie : Bits n4 → V → Bits l) (x y : Bits n) : Bits l :=
  let x₁ : Bits n1 := seg x 0 _
  let y₁ : Bits n1 := seg y 0 _
  let x₂ : Bits (n - n1) := seg x n1 _
  let y₂ : Bits (n - n1) := seg y n1 _
  let x₃ : Bits n3 := seg x₂ 0 _
  let y₃ : Bits n3 := seg y₂ 0 _
  let y₄ : Bits n4 := seg y₂ n3 _
  let z : K := eK (prefixBits (eL.symm (eL x₁ * eL y₁)))
  let adv : Bits a := cat4 _ x₁ y₁ (eK.symm (paperP eK x₂ z)) (eK.symm (paperP eK y₂ z))
  ie y₄ (cb x₃ y₃ adv)

/-- The random choices of steps 1, 2 and 4 of the sampler: `φ = (1 ‖ x1t, xt, x3, 1 ‖ y1t, yt, y3)
∈ 𝓡₁`, `x₄`, the other bits `x5` of `x₅`, and the other bits `y5` of `y₅`. -/
structure SampR (n1 r n3 n4 n5 : ℕ) where
  x1t : Bits (n1 - 1)
  xt : Bits r
  x3 : Bits n3
  y1t : Bits (n1 - 1)
  yt : Bits r
  y3 : Bits n3
  x4 : Bits n4
  x5 : Bits n5
  y5 : Bits n5
deriving DecidableEq

/-- `SampR` is a product of sets of strings. -/
def SampR.equiv (n1 r n3 n4 n5 : ℕ) : SampR n1 r n3 n4 n5 ≃
    (Bits (n1 - 1) × Bits r × Bits n3) × (Bits (n1 - 1) × Bits r × Bits n3) × Bits n4 × Bits n5 ×
      Bits n5 where
  toFun s := ((s.x1t, s.xt, s.x3), (s.y1t, s.yt, s.y3), s.x4, s.x5, s.y5)
  invFun p := ⟨p.1.1, p.1.2.1, p.1.2.2, p.2.1.1, p.2.1.2.1, p.2.1.2.2, p.2.2.1, p.2.2.2.1,
    p.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance (n1 r n3 n4 n5 : ℕ) : Fintype (SampR n1 r n3 n4 n5) :=
  Fintype.ofEquiv _ (SampR.equiv n1 r n3 n4 n5).symm

instance (n1 r n3 n4 n5 : ℕ) : Nonempty (SampR n1 r n3 n4 n5) :=
  ⟨⟨fun _ => false, fun _ => false, fun _ => false, fun _ => false, fun _ => false, fun _ => false,
    fun _ => false, fun _ => false, fun _ => false⟩⟩

/-- Solving (C1): `u^{(0)} = ũ - Σ_{i ≥ 1} u^{(i)} z^i`. -/
noncomputable def solve0 {m r : ℕ} {K : Type} [Field K] (eK : Bits r ≃ K) (ut : Bits r) (u : Bits m)
    (z : K) : Bits r :=
  eK.symm (eK ut - tailQ eK u z)

/-- `(u₃, u₄, u₅')` as one string, of the length `n - n₁ - r` of `u₂` without `u₂^{(0)}`. -/
def join345 {n n1 r n3 n4 : ℕ} (u3 : Bits n3) (u4 : Bits n4) (u5 : Bits (n - n1 - r - n3 - n4)) :
    Bits (n - n1 - r) :=
  cat2 _ u3 (cat2 (n - n1 - r - n3) u4 u5)

/-- Step 1: `v = AdvCB(x₃, y₃, x₁ ‖ y₁ ‖ x̃₂ ‖ ỹ₂)`. -/
def blkV {n1 r n3 n4 n5 a : ℕ} {V : Type} (cb : Bits n3 → Bits n3 → Bits a → V)
    (ρ : SampR n1 r n3 n4 n5) : V :=
  cb ρ.x3 ρ.y3 (cat4 a (mkOne ρ.x1t) (mkOne ρ.y1t) ρ.xt ρ.yt)

/-- Steps 2 and 4: the pair `(x, y)` from the choices `ρ` and the solution `y₄` of (C3):
`x = x₁ ‖ x₃ ‖ x₄ ‖ x₅' ‖ x₂^{(0)}` with `x₂^{(0)}` from (C1), and likewise `y`. -/
noncomputable def blkPair {n n1 r n3 n4 : ℕ} {L K : Type} [Field L] [Field K]
    (eL : Bits n1 ≃ L) (eK : Bits r ≃ K) (ρ : SampR n1 r n3 n4 (n - n1 - r - n3 - n4))
    (y4 : Bits n4) : Bits n × Bits n :=
  let x₁ : Bits n1 := mkOne ρ.x1t
  let y₁ : Bits n1 := mkOne ρ.y1t
  let z : K := eK (prefixBits (eL.symm (eL x₁ * eL y₁)))
  let ux : Bits (n - n1 - r) := join345 (n := n) (n1 := n1) ρ.x3 ρ.x4 ρ.x5
  let uy : Bits (n - n1 - r) := join345 (n := n) (n1 := n1) ρ.y3 y4 ρ.y5
  (cat2 n x₁ (cat2 (n - n1) ux (solve0 eK ρ.xt ux z)),
    cat2 n y₁ (cat2 (n - n1) uy (solve0 eK ρ.yt uy z)))

/-- The solutions `y₄` of (C3), `IExt_ℓ(y₄, v) = w`. -/
def solSet {n4 l : ℕ} {V : Type} (ie : Bits n4 → V → Bits l) (v : V) (w : Bits l) :
    Finset (Bits n4) :=
  univ.filter fun y4 => ie y4 v = w

/-- The uniform distribution on `S` (and the point `d` if `S` is empty, which does not occur). -/
noncomputable def unifOr {α : Type} (S : Finset α) (d : α) : PMF α :=
  if h : S.Nonempty then Paper.unif S h else PMF.pure d

/-- **The sampler of Theorem C.28(iii) and Theorem 2.8(iii)**, on input `w`: pick the choices of
steps 1, 2, 4 uniformly; pick `y₄` uniformly among the solutions of (C3); output the pair. -/
noncomputable def blkSamp {n n1 r n3 n4 a l : ℕ} {L K V : Type} [Field L] [Field K]
    (eL : Bits n1 ≃ L) (eK : Bits r ≃ K) (cb : Bits n3 → Bits n3 → Bits a → V)
    (ie : Bits n4 → V → Bits l) (w : Bits l) : PMF (Bits n × Bits n) := do
  let ρ ← Paper.unif (univ : Finset (SampR n1 r n3 n4 (n - n1 - r - n3 - n4))) univ_nonempty
  let y4 ← unifOr (solSet ie (blkV cb ρ) w) (fun _ => false)
  return blkPair eL eK ρ y4

section SampProof

variable {n n1 r n3 n4 a l : ℕ} {L K V : Type} [Field L] [Field K]

/-- The blocks of the string `x₁ ‖ (x₃ ‖ x₄ ‖ x₅') ‖ x₀`. -/
lemma blocks_mk (hlay : n1 + n3 + n4 + r ≤ n) (x1 : Bits n1) (u3 : Bits n3) (u4 : Bits n4)
    (u5 : Bits (n - n1 - r - n3 - n4)) (u0 : Bits r) :
    let x := cat2 n x1 (cat2 (n - n1) (join345 (n := n) (n1 := n1) u3 u4 u5) u0)
    seg x 0 n1 = x1 ∧ seg x n1 (n - n1) = cat2 (n - n1) (join345 (n := n) (n1 := n1) u3 u4 u5) u0 ∧
      seg (seg x n1 (n - n1)) 0 n3 = u3 ∧ seg (seg x n1 (n - n1)) n3 n4 = u4 := by
  intro x
  have e1 : n = n1 + (n - n1) := by omega
  have e2 : n - n1 = (n - n1 - r) + r := by omega
  have e3 : n - n1 - r = n3 + (n - n1 - r - n3) := by omega
  have e4 : n - n1 - r - n3 = n4 + (n - n1 - r - n3 - n4) := by omega
  have s2 : seg x n1 (n - n1) = cat2 (n - n1) (join345 (n := n) (n1 := n1) u3 u4 u5) u0 :=
    seg_cat2_snd e1 _ _
  refine ⟨seg_cat2_fst e1 _ _, s2, ?_, ?_⟩
  · rw [s2, seg_cat2_left e2 _ _ (by omega), join345, seg_cat2_fst e3]
  · rw [s2, seg_cat2_left e2 _ _ (by omega), join345, seg_cat2_right e3 _ _ le_rfl (by omega),
      Nat.sub_self, seg_cat2_fst e4]

/-- A choice with a solution `y₄` of (C3) gives a pair of Theorem 2.8(ii). -/
lemma blkPair_mem (eL : Bits n1 ≃ L) (eK : Bits r ≃ K) (cb : Bits n3 → Bits n3 → Bits a → V)
    (ie : Bits n4 → V → Bits l) (hlay : n1 + n3 + n4 + r ≤ n) (hn1 : 0 < n1) (hr : 0 < r)
    (w : Bits l) (ρ : SampR n1 r n3 n4 (n - n1 - r - n3 - n4)) (y4 : Bits n4)
    (hy4 : ie y4 (blkV cb ρ) = w) :
    blkPair (n := n) eL eK ρ y4 ∈ onePre (blkExt eL eK cb ie) w := by
  have e2 : n - n1 = (n - n1 - r) + r := by omega
  obtain ⟨hx1, hx2, hx3, -⟩ := blocks_mk hlay (mkOne ρ.x1t) ρ.x3 ρ.x4 ρ.x5
    (solve0 eK ρ.xt (join345 (n := n) (n1 := n1) ρ.x3 ρ.x4 ρ.x5)
      (eK (prefixBits (eL.symm (eL (mkOne ρ.x1t) * eL (mkOne ρ.y1t))))))
  obtain ⟨hy1, hy2, hy3, hy4'⟩ := blocks_mk hlay (mkOne ρ.y1t) ρ.y3 y4 ρ.y5
    (solve0 eK ρ.yt (join345 (n := n) (n1 := n1) ρ.y3 y4 ρ.y5)
      (eK (prefixBits (eL.symm (eL (mkOne ρ.x1t) * eL (mkOne ρ.y1t))))))
  refine Finset.mem_filter.2 ⟨Finset.mem_univ _, firstOne_cat2 hn1 _ _ (mkOne_firstOne _),
    firstOne_cat2 hn1 _ _ (mkOne_firstOne _), ?_⟩
  simp only [blkPair, blkExt]
  rw [hx3, hy3, hy4', hx1, hy1, hx2, hy2, paperP_cat2 eK hr e2, paperP_cat2 eK hr e2]
  simp only [solve0, Equiv.apply_symm_apply, sub_add_cancel, Equiv.symm_apply_apply]
  exact hy4

lemma cat2_inj {a b N : ℕ} (hN : N = a + b) {u u' : Bits a} {v v' : Bits b}
    (h : cat2 N u v = cat2 N u' v') : u = u' ∧ v = v' := by
  have h1 := congrArg (fun x => seg x 0 a) h
  have h2 := congrArg (fun x => seg x a b) h
  simp only [seg_cat2_fst hN, seg_cat2_snd hN] at h1 h2
  exact ⟨h1, h2⟩

lemma join345_inj (hlay : n1 + n3 + n4 + r ≤ n) {u3 u3' : Bits n3} {u4 u4' : Bits n4}
    {u5 u5' : Bits (n - n1 - r - n3 - n4)}
    (h : join345 (n := n) (n1 := n1) (r := r) u3 u4 u5 = join345 (n := n) (n1 := n1) u3' u4' u5') :
    u3 = u3' ∧ u4 = u4' ∧ u5 = u5' := by
  obtain ⟨h1, h2⟩ := cat2_inj (by omega) h
  obtain ⟨h3, h4⟩ := cat2_inj (by omega) h2
  exact ⟨h1, h3, h4⟩

lemma solve0_inj {m : ℕ} (eK : Bits r ≃ K) {ut ut' : Bits r} (u : Bits m) (z : K)
    (h : solve0 eK ut u z = solve0 eK ut' u z) : ut = ut' := by
  unfold solve0 at h
  exact eK.injective (sub_left_injective (eK.symm.injective h))

/-- Different choices give different pairs. -/
lemma blkPair_inj (eL : Bits n1 ≃ L) (eK : Bits r ≃ K) (hlay : n1 + n3 + n4 + r ≤ n)
    {ρ ρ' : SampR n1 r n3 n4 (n - n1 - r - n3 - n4)} {y4 y4' : Bits n4}
    (h : blkPair (n := n) eL eK ρ y4 = blkPair eL eK ρ' y4') : ρ = ρ' ∧ y4 = y4' := by
  simp only [blkPair, Prod.mk.injEq] at h
  obtain ⟨hx, hy⟩ := h
  obtain ⟨hx1, hx2⟩ := cat2_inj (by omega) hx
  obtain ⟨hy1, hy2⟩ := cat2_inj (by omega) hy
  obtain ⟨hux, hx0⟩ := cat2_inj (by omega) hx2
  obtain ⟨huy, hy0⟩ := cat2_inj (by omega) hy2
  have e1 := mkOne_injective hx1
  have e2 := mkOne_injective hy1
  obtain ⟨e3, e4, e5⟩ := join345_inj hlay hux
  obtain ⟨e6, e7, e8⟩ := join345_inj hlay huy
  rw [hux, hx1, hy1] at hx0
  rw [huy, hx1, hy1] at hy0
  have e9 := solve0_inj eK _ _ hx0
  have e10 := solve0_inj eK _ _ hy0
  refine ⟨?_, e7⟩
  cases ρ; cases ρ'
  simp_all

/-- `u₂` without its last `r` bits is `u₃ ‖ u₄ ‖ u₅'`. -/
lemma join345_seg (hlay : n1 + n3 + n4 + r ≤ n) (u2 : Bits (n - n1)) :
    join345 (n := n) (n1 := n1) (seg u2 0 n3) (seg u2 n3 n4) (seg u2 (n3 + n4) (n - n1 - r - n3 - n4))
      = seg u2 0 (n - n1 - r) := by
  funext i
  have hi := i.isLt
  simp only [join345, cat2, seg_apply]
  split_ifs <;> first | rfl | omega | (congr 1; ext; simp; omega)

/-- Every pair of Theorem 2.8(ii) comes from a choice and a solution `y₄` of (C3). -/
lemma blkPair_surj (eL : Bits n1 ≃ L) (eK : Bits r ≃ K) (cb : Bits n3 → Bits n3 → Bits a → V)
    (ie : Bits n4 → V → Bits l) (hlay : n1 + n3 + n4 + r ≤ n) (hn1 : 0 < n1) (hr : 0 < r)
    (w : Bits l) (p : Bits n × Bits n) (hp : p ∈ onePre (blkExt eL eK cb ie) w) :
    ∃ ρ y4, ie y4 (blkV cb ρ) = w ∧ blkPair (n := n) eL eK ρ y4 = p := by
  obtain ⟨x, y⟩ := p
  obtain ⟨-, hx, hy, hE⟩ := Finset.mem_filter.1 hp
  have e1 : n = n1 + (n - n1) := by omega
  have e2 : n - n1 = (n - n1 - r) + r := by omega
  set x1 := seg x 0 n1 with hx1d
  set y1 := seg y 0 n1 with hy1d
  set x2 := seg x n1 (n - n1) with hx2d
  set y2 := seg y n1 (n - n1) with hy2d
  set ux := seg x2 0 (n - n1 - r) with huxd
  set uy := seg y2 0 (n - n1 - r) with huyd
  have hfx : FirstOne x1 := fun h => by
    have := hx (by omega); rw [hx1d, seg_apply, dif_pos (by simp; omega)]; simpa using this
  have hfy : FirstOne y1 := fun h => by
    have := hy (by omega); rw [hy1d, seg_apply, dif_pos (by simp; omega)]; simpa using this
  set z : K := eK (prefixBits (eL.symm (eL x1 * eL y1))) with hzd
  set xt : Bits r := eK.symm (paperP eK x2 z) with hxtd
  set yt : Bits r := eK.symm (paperP eK y2 z) with hytd
  have hjx := join345_seg (r := r) hlay x2
  have hjy := join345_seg (r := r) hlay y2
  rw [← huxd] at hjx
  rw [← huyd] at hjy
  have hsx : solve0 eK xt ux z = seg x2 (n - n1 - r) r := by
    have := paperP_cat2 eK hr e2 ux (seg x2 (n - n1 - r) r) z
    rw [cat2_seg e2] at this
    rw [solve0, hxtd, Equiv.apply_symm_apply, this, add_sub_cancel_right, Equiv.symm_apply_apply]
  have hsy : solve0 eK yt uy z = seg y2 (n - n1 - r) r := by
    have := paperP_cat2 eK hr e2 uy (seg y2 (n - n1 - r) r) z
    rw [cat2_seg e2] at this
    rw [solve0, hytd, Equiv.apply_symm_apply, this, add_sub_cancel_right, Equiv.symm_apply_apply]
  refine ⟨⟨fun j => x1 ⟨j.val + 1, by have := j.isLt; omega⟩, xt, seg x2 0 n3,
    fun j => y1 ⟨j.val + 1, by have := j.isLt; omega⟩, yt, seg y2 0 n3, seg x2 n3 n4,
    seg x2 (n3 + n4) _, seg y2 (n3 + n4) _⟩, seg y2 n3 n4, ?_, ?_⟩
  · simp only [blkV, mkOne_tail hfx, mkOne_tail hfy]
    exact hE
  · simp only [blkPair, mkOne_tail hfx, mkOne_tail hfy]
    rw [← hzd, hjx, hjy, hsx, hsy, huxd, huyd, cat2_seg e2, cat2_seg e2, hx2d, hy2d,
      hx1d, hy1d, cat2_seg e1, cat2_seg e1]

end SampProof

/-- A uniform choice of `i`, followed by a uniform element of `S i`, is a uniform element of the
union, if the sets `S i` are disjoint and have the same size. -/
lemma bind_unif_disjoint {ι α : Type} [Fintype ι] [Nonempty ι] [DecidableEq α] (S : ι → Finset α)
    (hS : ∀ i, (S i).Nonempty) (M : ℕ) (hM : ∀ i, (S i).card = M)
    (hdisj : ∀ i j x, x ∈ S i → x ∈ S j → i = j) (T : Finset α) (hT : ∀ x, x ∈ T ↔ ∃ i, x ∈ S i)
    (hTne : T.Nonempty) :
    (Paper.unif (univ : Finset ι) univ_nonempty).bind (fun i => Paper.unif (S i) (hS i)) =
      Paper.unif T hTne := by
  classical
  have hM0 : M ≠ 0 := by
    have := hM (Classical.arbitrary ι); rw [← this]; exact (hS _).card_pos.ne'
  have hTc : T.card = Fintype.card ι * M := by
    have : T = univ.biUnion S := by ext x; simp [hT]
    rw [this, Finset.card_biUnion (fun i _ j _ hij => Finset.disjoint_left.2 fun x hi hj =>
      hij (hdisj i j x hi hj))]
    simp [hM]
  ext x
  rw [PMF.bind_apply, Paper.unif_apply]
  by_cases hx : x ∈ T
  · obtain ⟨i0, hi0⟩ := (hT x).1 hx
    rw [tsum_eq_single i0]
    · rw [Paper.unif_apply, Paper.unif_apply, if_pos (Finset.mem_univ _), if_pos hi0, if_pos hx,
        hM, hTc, Finset.card_univ, Nat.cast_mul, ENNReal.mul_inv (Or.inr (by simp))
          (Or.inr (by exact_mod_cast hM0))]
    · intro j hj
      rw [Paper.unif_apply (S j), if_neg fun h => hj (hdisj j i0 x h hi0), mul_zero]
  · rw [if_neg hx]
    refine ENNReal.tsum_eq_zero.2 fun j => ?_
    rw [Paper.unif_apply (S j), if_neg fun h => hx ((hT x).2 ⟨j, h⟩), mul_zero]

/-- **The output of the sampler is uniform on the pairs of Theorem 2.8(ii)** (Theorem C.28(iii),
and Theorem 2.8(iii) through `φ ∈ 𝓡₁`), if all the sets of solutions of (C3) have the same size
`M ≥ 1`, which (L2) gives. Every choice gives exactly one pair, and every pair comes from exactly
one choice. -/
theorem blkSamp_uniform {n n1 r n3 n4 a l : ℕ} {L K V : Type} [Field L] [Field K]
    (eL : Bits n1 ≃ L) (eK : Bits r ≃ K) (cb : Bits n3 → Bits n3 → Bits a → V)
    (ie : Bits n4 → V → Bits l) (hlay : n1 + n3 + n4 + r ≤ n) (hn1 : 0 < n1) (hr : 0 < r)
    (M : ℕ) (hM0 : 0 < M) (hM : ∀ v w, (solSet ie v w).card = M) (w : Bits l) :
    ∃ h : (onePre (blkExt (n := n) eL eK cb ie) w).Nonempty,
      blkSamp eL eK cb ie w = Paper.unif (onePre (blkExt eL eK cb ie) w) h := by
  classical
  have hne : ∀ v, (solSet ie v w).Nonempty := fun v => Finset.card_pos.1 (hM v w ▸ hM0)
  let S : SampR n1 r n3 n4 (n - n1 - r - n3 - n4) → Finset (Bits n × Bits n) := fun ρ =>
    (solSet ie (blkV cb ρ) w).image (blkPair eL eK ρ)
  have hinj : ∀ ρ, Function.Injective (blkPair (n := n) eL eK ρ) := fun ρ _ _ h =>
    (blkPair_inj eL eK hlay h).2
  have hS : ∀ ρ, (S ρ).Nonempty := fun ρ => (hne _).image _
  have hSc : ∀ ρ, (S ρ).card = M := fun ρ => by
    rw [Finset.card_image_of_injective _ (hinj ρ), hM]
  have hdisj : ∀ ρ ρ' p, p ∈ S ρ → p ∈ S ρ' → ρ = ρ' := by
    intro ρ ρ' p h1 h2
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 h1
    obtain ⟨y', -, hy'⟩ := Finset.mem_image.1 h2
    exact (blkPair_inj eL eK hlay hy'.symm).1
  have hT : ∀ p, p ∈ onePre (blkExt (n := n) eL eK cb ie) w ↔ ∃ ρ, p ∈ S ρ := by
    intro p
    constructor
    · intro hp
      obtain ⟨ρ, y4, hy4, rfl⟩ := blkPair_surj eL eK cb ie hlay hn1 hr w p hp
      exact ⟨ρ, Finset.mem_image.2 ⟨y4, Finset.mem_filter.2 ⟨Finset.mem_univ _, hy4⟩, rfl⟩⟩
    · rintro ⟨ρ, hp⟩
      obtain ⟨y4, hy4, rfl⟩ := Finset.mem_image.1 hp
      exact blkPair_mem eL eK cb ie hlay hn1 hr w ρ y4 (Finset.mem_filter.1 hy4).2
  have hTne : (onePre (blkExt (n := n) eL eK cb ie) w).Nonempty := by
    obtain ⟨p, hp⟩ := hS (Classical.arbitrary _)
    exact ⟨p, (hT p).2 ⟨_, hp⟩⟩
  refine ⟨hTne, ?_⟩
  rw [← bind_unif_disjoint S hS M hSc hdisj _ hT hTne]
  unfold blkSamp
  congr 1
  funext ρ
  rw [unifOr, dif_pos (hne _)]
  exact (PMF.bind_pure_comp _ _).trans (unif_map _ (hinj ρ) _ _ _ (hS ρ) rfl)

/-! ### Step 3 for the seeded extractor of `hashFam`

The Lean function for (L2) is `seededHash` (`Explicit/SeededExt.lean`): `y₄ = (x₀, t)` with
`x₀ ∈ 𝔽_{2^b}` (as `b` bits) and the seed `(u, v)`, the output is the first bits of
`(x₀ + Σ_i t_i u^{i+1}) · v*`, with `v* = v` if `v ≠ 0` and `v* = 1` if `v = 0`. The solutions
`y₄` of `IExt_ℓ(y₄, v) = w` are obtained without Gaussian elimination: `t` is free, `w'` is any
`b`-bit string that begins with `w`, and `x₀ = w'/v* - Σ_i t_i u^{i+1}`. -/

section Hash

variable {Kb : Type} [Field Kb] [DecidableEq Kb] {b : ℕ}

/-- `IExt_ℓ(y₄, v_{[d_ie]})` for the hash with the field `𝔽_{2^b}` (`e`), input length `n₄` and
output length `rh`. -/
noncomputable def hashIE (e : Bits b ≃ Kb) (n4 rh l : ℕ) {m : ℕ} (y4 : Bits n4) (v : Bits m) :
    Bits l :=
  prefixBits (seededHash e n4 rh y4 (prefixBits v))

/-- **Step 3 for the hash**: the solution `y₄ = (x₀, t)` of `IExt_ℓ(y₄, v) = w` given by the
random choices `wt` (the bits of `w'` after `w`) and `t`. -/
noncomputable def hashSamp (e : Bits b ≃ Kb) (n4 : ℕ) {l m : ℕ} (v : Bits m) (w : Bits l)
    (ρ : Bits (b - l) × Bits (n4 - b)) : Bits n4 :=
  if h : b ≤ n4 then
    let s : Bits b × Bits b := splitBits b b (two_mul b) (prefixBits v)
    let w' : Bits b := cat2 b w ρ.1
    (splitBits b (n4 - b) (Nat.add_sub_of_le h).symm).symm
      (e.symm (e w' / star (e s.2) - (bitPoly ρ.2).eval (e s.1)), ρ.2)
  else fun _ => false

lemma prefixBits_prefixBits {a c d : ℕ} (h1 : d ≤ c) (u : Bits a) :
    (prefixBits (prefixBits u : Bits c) : Bits d) = prefixBits u := by
  funext i
  have hi := i.isLt
  simp only [prefixBits]
  rw [dif_pos (by omega)]

lemma prefixBits_cat2 {a c N : ℕ} (hN : N = a + c) (u : Bits a) (v : Bits c) :
    (prefixBits (cat2 N u v) : Bits a) = u := by
  funext i
  have hi := i.isLt
  simp only [prefixBits]
  rw [dif_pos (by omega)]
  exact cat2_apply_lt _ _ ⟨i.val, _⟩ hi

lemma prefixBits_eq_seg {a N : ℕ} (u : Bits N) : (prefixBits u : Bits a) = seg u 0 a := by
  funext i
  simp [prefixBits, seg_apply]

lemma seededHash_split (e : Bits b ≃ Kb) {n4 rh : ℕ} (h : b ≤ n4) (x0 : Bits b)
    (t : Bits (n4 - b)) (s : Bits (2 * b)) :
    seededHash e n4 rh ((splitBits b (n4 - b) (Nat.add_sub_of_le h).symm).symm (x0, t)) s =
      prefixBits (e.symm (hashK (e x0, t) (e (splitBits b b (two_mul b) s).1) *
        star (e (splitBits b b (two_mul b) s).2))) := by
  rw [seededHash, dif_pos h, Equiv.apply_symm_apply]
  rfl

variable (e : Bits b ≃ Kb) {n4 rh l m : ℕ}

lemma hashSamp_spec (h : b ≤ n4) (hl : l ≤ rh) (v : Bits m) (w : Bits l)
    (ρ : Bits (b - l) × Bits (n4 - b)) (hlb : l ≤ b) :
    hashIE e n4 rh l (hashSamp e n4 v w ρ) v = w := by
  unfold hashIE hashSamp
  rw [dif_pos h, seededHash_split e h]
  simp only [hashK, Equiv.apply_symm_apply, sub_add_cancel]
  rw [div_mul_cancel₀ _ (star_ne_zero _), Equiv.symm_apply_apply, prefixBits_prefixBits hl,
    prefixBits_cat2 (by omega)]

lemma hashSamp_injective (h : b ≤ n4) (v : Bits m) (w : Bits l) (hlb : l ≤ b) :
    Function.Injective (hashSamp e n4 v w) := by
  intro ρ ρ' hρ
  unfold hashSamp at hρ
  rw [dif_pos h, dif_pos h] at hρ
  have h2 := (splitBits b (n4 - b) (Nat.add_sub_of_le h).symm).symm.injective hρ
  simp only [Prod.mk.injEq] at h2
  obtain ⟨h3, h4⟩ := h2
  rw [h4] at h3
  have h5 := (div_left_inj' (star_ne_zero _)).1 (sub_left_injective (e.symm.injective h3))
  obtain ⟨-, h6⟩ := cat2_inj (show b = l + (b - l) by omega) (e.injective h5)
  exact Prod.ext h6 h4

lemma hashSamp_surj (h : b ≤ n4) (hl : l ≤ rh) (hlb : l ≤ b) (v : Bits m) (w : Bits l)
    (y4 : Bits n4) (hy : hashIE e n4 rh l y4 v = w) : ∃ ρ, hashSamp e n4 v w ρ = y4 := by
  set φ := splitBits b (n4 - b) (Nat.add_sub_of_le h).symm with hφ
  obtain ⟨⟨x0, t⟩, hxt⟩ : ∃ p, φ.symm p = y4 := ⟨φ y4, φ.symm_apply_apply y4⟩
  set s := splitBits b b (two_mul b) (prefixBits v : Bits (2 * b)) with hs
  set w' : Bits b := e.symm (hashK (e x0, t) (e s.1) * star (e s.2)) with hw'
  have hpre : (prefixBits w' : Bits l) = w := by
    rw [← hy, hashIE, ← hxt, seededHash_split e h, ← hs, prefixBits_prefixBits hl]
  refine ⟨(seg w' l (b - l), t), ?_⟩
  unfold hashSamp
  rw [dif_pos h, ← hxt, ← hφ, ← hs]
  dsimp only
  congr 2
  rw [← hpre, prefixBits_eq_seg, cat2_seg (by omega), hw', Equiv.apply_symm_apply,
    mul_div_cancel_right₀ _ (star_ne_zero _), hashK, add_sub_cancel_right, Equiv.symm_apply_apply]

/-- The solutions of (C3) for the hash are the outputs of `hashSamp`. -/
lemma hashSamp_image (h : b ≤ n4) (hl : l ≤ rh) (hlb : l ≤ b) (v : Bits m) (w : Bits l) :
    (univ : Finset (Bits (b - l) × Bits (n4 - b))).image (hashSamp e n4 v w) =
      solSet (hashIE e n4 rh l) v w := by
  ext y4
  constructor
  · intro hy
    obtain ⟨ρ, -, rfl⟩ := Finset.mem_image.1 hy
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hashSamp_spec e h hl v w ρ hlb⟩
  · intro hy
    obtain ⟨ρ, hρ⟩ := hashSamp_surj e h hl hlb v w y4 (Finset.mem_filter.1 hy).2
    exact Finset.mem_image.2 ⟨ρ, Finset.mem_univ _, hρ⟩

/-- The set of solutions of (C3) for the hash has `2^{b-ℓ} · 2^{n₄-b}` elements. -/
lemma card_solSet_hash (h : b ≤ n4) (hl : l ≤ rh) (hlb : l ≤ b) (v : Bits m) (w : Bits l) :
    (solSet (hashIE e n4 rh l) v w).card = 2 ^ (b - l) * 2 ^ (n4 - b) := by
  rw [← hashSamp_image e h hl hlb, Finset.card_image_of_injective _ (hashSamp_injective e h v w hlb),
    Finset.card_univ, Fintype.card_prod, card_bits, card_bits]

/-- **Step 3 for the hash**: `hashSamp` with uniform random choices outputs a uniform solution
`y₄` of (C3). -/
theorem hashSamp_uniform (h : b ≤ n4) (hl : l ≤ rh) (hlb : l ≤ b) (v : Bits m) (w : Bits l)
    (hne : (solSet (hashIE e n4 rh l) v w).Nonempty) :
    (Paper.unif (univ : Finset (Bits (b - l) × Bits (n4 - b))) univ_nonempty).map
      (hashSamp e n4 v w) = Paper.unif (solSet (hashIE e n4 rh l) v w) hne :=
  unif_map _ (hashSamp_injective e h v w hlb) _ _ _ hne (hashSamp_image e h hl hlb v w)

/-- If some output of the hash has its last bit `1`, then `b ≤ n₄` and `ℓ ≤ rh` (otherwise the hash
is constant, or its truncation ends with zeros). -/
lemma hashIE_conds (hl0 : 0 < l) (y4 : Bits n4) (v : Bits m)
    (h1 : hashIE e n4 rh l y4 v ⟨l - 1, by omega⟩ = true) : b ≤ n4 ∧ l ≤ rh := by
  unfold hashIE prefixBits at h1
  by_cases hlr : l - 1 < rh
  · rw [dif_pos hlr] at h1
    refine ⟨?_, by omega⟩
    by_contra hb
    rw [seededHash, dif_neg hb] at h1
    exact Bool.false_ne_true h1
  · rw [dif_neg hlr] at h1; exact absurd h1 Bool.false_ne_true

/-- Property (ii) gives an output whose last bit is `1`. -/
lemma oneBalanced_lastOne {n l : ℕ} {Ext : Bits n → Bits n → Bits l} (hbal : OneBalanced Ext) :
    ∃ x y : Bits n, ∀ h : 0 < l, Ext x y ⟨l - 1, by omega⟩ = true := by
  have hne : (onePre Ext fun _ => true).Nonempty := by
    refine Finset.card_pos.1 (Nat.pos_of_ne_zero fun h0 => ?_)
    have := hbal fun _ => true
    rw [h0, zero_mul] at this
    exact (pow_pos (by norm_num : 0 < 2) _).ne' this.symm
  obtain ⟨⟨x, y⟩, hp⟩ := hne
  exact ⟨x, y, fun h => congrFun (Finset.mem_filter.1 hp).2.2.2 _⟩

/-- **The sampler for the hash outputs a uniform pair of Theorem 2.8(ii)**, as soon as some output
of the extractor ends with the bit `1` (the sizes needed by step 3 follow from it; property (ii)
gives such an output, `oneBalanced_lastOne`). -/
theorem blkSamp_hash_uniform {n n1 r n3 n4 a l rh : ℕ} {L K : Type} [Field L] [Field K]
    (eL : Bits n1 ≃ L) (eK : Bits r ≃ K) (cb : Bits n3 → Bits n3 → Bits a → Bits m)
    (hlay : n1 + n3 + n4 + r ≤ n) (hn1 : 0 < n1) (hr : 0 < r) (hrh : rh ≤ b)
    (hone : ∃ x y : Bits n, ∀ h : 0 < l,
      blkExt eL eK cb (hashIE e n4 rh l) x y ⟨l - 1, by omega⟩ = true) (w : Bits l) :
    ∃ h : (onePre (blkExt (n := n) eL eK cb (hashIE e n4 rh l)) w).Nonempty,
      blkSamp eL eK cb (hashIE e n4 rh l) w =
        Paper.unif (onePre (blkExt eL eK cb (hashIE e n4 rh l)) w) h := by
  classical
  rcases Nat.eq_zero_or_pos l with hl0 | hl0
  · subst hl0
    refine blkSamp_uniform eL eK cb _ hlay hn1 hr (2 ^ n4) (by positivity) (fun v w => ?_) w
    rw [show solSet (hashIE e n4 rh 0) v w = univ from
      Finset.filter_true_of_mem fun y _ => Subsingleton.elim _ _, Finset.card_univ, card_bits]
  · obtain ⟨x, y, hxy⟩ := hone
    have hE := hxy hl0
    obtain ⟨hb, hl⟩ := hashIE_conds e hl0 _ _ hE
    exact blkSamp_uniform eL eK cb _ hlay hn1 hr _ (by positivity)
      (fun v w => card_solSet_hash e hb hl (by omega) v w) w

end Hash

/-! ### Theorem 2.8(iii) for the extractor of Definition C.27 -/

section Paper

variable {C cv αie Cie : ℝ} {n : ℕ} {L K : Type} [Field L] [Field K]

/-- `IExt_ℓ(y₄, v_{[d_ie]})` in Definition C.27. -/
noncomputable def paperIE (F2 : IEFam αie Cie) (n l : ℕ) {m : ℕ} (y4 : Bits (shN4 n)) (v : Bits m) :
    Bits l :=
  prefixBits (F2.ext (shN4 n) (shEie cv αie Cie n) y4 (prefixBits v))

/-- `paperExt` is `blkExt` for the lengths and functions of Definition C.27. -/
lemma paperExt_eq_blk (F1 : CBFam C cv) (F2 : IEFam αie Cie) (eL : Bits (shN1 C n) ≃ L)
    (eK : Bits (shR C n) ≃ K) (l : ℕ) :
    paperExt F1 F2 n eL eK l =
      blkExt eL eK (F1.cb (shN3 n) (shA C n) (shEcb C n)) (paperIE (cv := cv) F2 n l) := rfl

/-- **The sampler of Theorem 2.8(iii)** for the extractor `Ext` of Definition C.27 with output
length `ℓ`, on input `w`: `blkSamp` with the blocks and functions of Definition C.27. -/
noncomputable def paperSamp (F1 : CBFam C cv) (F2 : IEFam αie Cie) (n : ℕ) (eL : Bits (shN1 C n) ≃ L)
    (eK : Bits (shR C n) ≃ K) (l : ℕ) (w : Bits l) : PMF (Bits n × Bits n) :=
  blkSamp eL eK (F1.cb (shN3 n) (shA C n) (shEcb C n)) (paperIE (cv := cv) F2 n l) w

/-- **Theorem 2.8(iii)** for `F2 = hashFam`: if the lengths of the blocks fit and some output ends
with the bit `1` (for instance if the extractor has property (ii)), then the sampler outputs a
uniform pair of (ii). -/
theorem paperSamp_uniform (F1 : CBFam C cv) (KH : ℕ → Type) [∀ j, Field (KH j)]
    [∀ j, DecidableEq (KH j)] (eH : ∀ j, Bits (j + 1) ≃ KH j) (hH : ∀ j, XorAdd (eH j))
    (eL : Bits (shN1 C n) ≃ L) (eK : Bits (shR C n) ≃ K) (l : ℕ)
    (hlay : shN1 C n + shN3 n + shN4 n + shR C n ≤ n) (hr : 0 < shR C n) (hr1 : shR C n ≤ shN1 C n)
    (hone : ∃ x y : Bits n, ∀ h : 0 < l,
      paperExt F1 (hashFam KH eH hH) n eL eK l x y ⟨l - 1, by omega⟩ = true) (w : Bits l) :
    ∃ h : (onePre (paperExt F1 (hashFam KH eH hH) n eL eK l) w).Nonempty,
      paperSamp F1 (hashFam KH eH hH) n eL eK l w =
        Paper.unif (onePre (paperExt F1 (hashFam KH eH hH) n eL eK l) w) h :=
  blkSamp_hash_uniform (eH _) eL eK _ hlay (by omega) hr
    (show 3 * (2 * (hashLen (shN4 n) (shEie cv (1 / 10) 12 n) + 1)) / 10 ≤
      hashLen (shN4 n) (shEie cv (1 / 10) 12 n) + 1 by omega) hone w

end Paper

end Explicit

end Cnmc
