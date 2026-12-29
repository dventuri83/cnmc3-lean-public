/-
# The concrete seeded extractors of the prime-free correlation breaker

* `IsSExt.comp_out`: a map with fibres of equal size applied to the output (a prefix, a bijection)
  keeps a strong seeded extractor; `IsSExt.comp_src`: so does a bijection on the source;
  `IsSExt.mono_eps`: a larger error.
* `blockH t m b o`: the block hash, `t` blocks of `m` bits, the (L2) hash `linHash m b o` with the
  same seed on every block (`blockExt`); `blockH_sext` is `blockExt_spec` for it.
-/
import Pseudorandom.Li17.Core
import Pseudorandom.Li17.IPF

open Finset Cnmc Cnmc.Explicit

namespace Prob

section Comp

variable {β β' σ ρ ρ' : Type*} [Fintype β] [DecidableEq β] [Fintype β'] [DecidableEq β']
  [Fintype σ] [DecidableEq σ] [Fintype ρ] [DecidableEq ρ] [Fintype ρ'] [DecidableEq ρ']

lemma IsSExt.mono_eps {E : β → σ → ρ} {k ε ε' : ℝ} (h : IsSExt E k ε) (hε : ε ≤ ε') :
    IsSExt E k ε' := fun PX h0 h1 h2 => (h PX h0 h1 h2).trans hε

/-- A map with fibres of equal size on the output. -/
lemma IsSExt.comp_out [Nonempty ρ] {E : β → σ → ρ} {k ε : ℝ} (h : IsSExt E k ε) (f : ρ → ρ')
    (hf : ∀ o', ((univ.filter fun o => f o = o').card : ℝ) * Fintype.card ρ' = Fintype.card ρ) :
    IsSExt (fun x s => f (E x s)) k ε := by
  intro PX h0 h1 h2
  refine le_trans ?_ (h PX h0 h1 h2)
  gcongr (1 / 2) * ?_
  refine sum_le_sum fun s _ => ?_
  set g : ρ → ℝ := fun o => (∑ x, if E x s = o then PX x * (1 / (Fintype.card σ : ℝ)) else 0) -
    1 / (Fintype.card ρ : ℝ) * (1 / (Fintype.card σ : ℝ)) with hg
  have hρ : (0 : ℝ) < Fintype.card ρ := by exact_mod_cast Fintype.card_pos
  have hρ' : (0 : ℝ) < Fintype.card ρ' := by
    exact_mod_cast Fintype.card_pos_iff.2 ⟨f (Classical.arbitrary ρ)⟩
  have key : ∀ o', (∑ x, if f (E x s) = o' then PX x * (1 / (Fintype.card σ : ℝ)) else 0) -
      1 / (Fintype.card ρ' : ℝ) * (1 / (Fintype.card σ : ℝ)) =
      ∑ o ∈ univ.filter fun o => f o = o', g o := by
    intro o'
    simp only [hg]
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
    congr 1
    · rw [sum_comm]
      refine sum_congr rfl fun x _ => ?_
      rw [sum_ite_eq (univ.filter fun o => f o = o') (E x s)]
      simp only [mem_filter, mem_univ, true_and]
    · have e := hf o'
      have hc : ((univ.filter fun o => f o = o').card : ℝ) =
          Fintype.card ρ / Fintype.card ρ' := by
        rw [eq_div_iff hρ'.ne']; exact e
      rw [hc]; field_simp
  calc ∑ o', |(∑ x, if f (E x s) = o' then PX x * (1 / (Fintype.card σ : ℝ)) else 0) -
        1 / (Fintype.card ρ' : ℝ) * (1 / (Fintype.card σ : ℝ))|
      = ∑ o', |∑ o ∈ univ.filter fun o => f o = o', g o| := sum_congr rfl fun o' _ => by
        rw [key]
    _ ≤ ∑ o', ∑ o ∈ univ.filter fun o => f o = o', |g o| :=
        sum_le_sum fun o' _ => abs_sum_le_sum_abs _ _
    _ = ∑ o, |g o| := sum_fiberwise univ f (fun o => |g o|)

/-- A bijection on the source. -/
lemma IsSExt.comp_src {E : β → σ → ρ} {k ε : ℝ} (h : IsSExt E k ε) (ψ : β' ≃ β) :
    IsSExt (fun x s => E (ψ x) s) k ε := by
  intro PX h0 h1 h2
  have h0' : ∀ x, 0 ≤ PX (ψ.symm x) := fun x => h0 _
  have h1' : ∑ x, PX (ψ.symm x) = 1 := by rw [Equiv.sum_comp ψ.symm PX]; exact h1
  have h2' : ∀ x, PX (ψ.symm x) ≤ (2 : ℝ) ^ (-k) := fun x => h2 _
  refine le_of_eq_of_le ?_ (h _ h0' h1' h2')
  congr 1
  refine sum_congr rfl fun s _ => sum_congr rfl fun o _ => ?_
  congr 2
  rw [← Equiv.sum_comp ψ]
  simp only [Equiv.symm_apply_apply]

/-- Bijections have fibres of size one. -/
lemma equiv_fibre (e : ρ ≃ ρ') (o' : ρ') :
    ((univ.filter fun o => e o = o').card : ℝ) * Fintype.card ρ' = Fintype.card ρ := by
  have : (univ.filter fun o => e o = o') = {e.symm o'} := by
    ext o; simp [Equiv.apply_eq_iff_eq_symm_apply]
  rw [this, card_singleton, Nat.cast_one, one_mul, Fintype.card_congr e]

end Comp

/-- `t·m` bits as `t` blocks of `m` bits. -/
def splitT (t m : ℕ) : BS (t * m) ≃ (Fin t → BS m) :=
  (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl Bool)).trans (Equiv.curry _ _ _)

/-- The block hash: `t` blocks of `m` bits, seed `2(b+1)` bits, output `t·o` bits. -/
noncomputable def blockH (t m b o : ℕ) (x : BS (t * m)) (s : BS (2 * (b + 1))) : BS (t * o) :=
  (splitT t o).symm (blockExt (linHash m b o) t (splitT t m x) s)

lemma blockH_sext {t m b o u : ℕ} (hb : b + 1 ≤ m) (ho : o + 3 * u ≤ b + 1)
    (hlog : Real.logb 2 m ≤ u) {Δ : ℝ} (hΔ : ((o : ℝ) + 2 * u) + u ≤ m - Δ) :
    IsSExt (blockH t m b o) (t * m - Δ) (t * ((2 : ℝ) ^ (-(u : ℝ)) + 2 ^ (-(u : ℝ)))) := by
  have hE := hash_sext hb ho hlog
  have hα : (Fintype.card (BS m) : ℝ) ≤ 2 ^ (m : ℝ) := (card_BS m).le
  have h1 := blockExt_spec (s0 := (u : ℝ)) (Δ := Δ) (by positivity) hE hα (by push_cast; linarith) t
  have h2 := (h1.comp_src (splitT t m)).comp_out (splitT t o).symm
    (fun o' => equiv_fibre (splitT t o).symm o')
  exact h2

/-! ### The inner product over `𝔽_{2^{q}}`, `q = qb + 1` -/

noncomputable instance (b : ℕ) : Fintype (HField b) := Fintype.ofEquiv _ (hEnc b)

lemma card_HField (b : ℕ) : Fintype.card (HField b) = 2 ^ (b + 1) := by
  rw [← Fintype.card_congr (hEnc b)]; simp [Fintype.card_fun]

/-- `2q` bits as an element of `𝔽_{2^q}²`. -/
noncomputable def encFq (qb : ℕ) : BS (2 * (qb + 1)) ≃ HField qb × HField qb :=
  (splitBits (qb + 1) (qb + 1) (two_mul _)).trans (Equiv.prodCongr (hEnc qb) (hEnc qb))

lemma hEnc_symm_add (b : ℕ) (f g : HField b) :
    (hEnc b).symm (f + g) = fun i => xor ((hEnc b).symm f i) ((hEnc b).symm g i) := by
  rw [Equiv.symm_apply_eq, hEnc_xor b, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- The bit as an element of `ZMod 2`. -/
def bZ (x : Bool) : ZMod 2 := if x then 1 else 0

lemma bZ_xor (x y : Bool) : bZ (xor x y) = bZ x + bZ y := by
  cases x <;> cases y <;> decide

/-- The additive projection: the first `mz` coordinates of the string of `f`. -/
noncomputable def projF (qb mz : ℕ) : HField qb →+ (Fin mz → ZMod 2) :=
  AddMonoidHom.mk' (fun f i => if hi : i.val < qb + 1 then bZ ((hEnc qb).symm f ⟨i.val, hi⟩) else 0)
    (by
      intro f g; funext i; simp only [Pi.add_apply, hEnc_symm_add, bZ_xor]
      split_ifs <;> simp)

lemma projF_surj (qb mz : ℕ) (h : mz ≤ qb + 1) : Function.Surjective (projF qb mz) := by
  intro z
  refine ⟨hEnc qb (fun i => if hi : i.val < mz then decide (z ⟨i.val, hi⟩ = 1) else false), ?_⟩
  funext i
  simp only [projF, AddMonoidHom.mk'_apply, Equiv.symm_apply_apply, dif_pos (show i.val < qb + 1 by omega),
    dif_pos i.isLt]
  have : ∀ w : ZMod 2, bZ (decide (w = 1)) = w := by decide
  exact this _

/-- `ZMod 2` strings as bit strings. -/
def zbits (mz : ℕ) : (Fin mz → ZMod 2) ≃ BS mz :=
  Equiv.arrowCongr (Equiv.refl _)
    { toFun := fun w => decide (w = 1), invFun := bZ,
      left_inv := by decide, right_inv := by decide }

/-- The inner product step: `Z = π(⟨x₁, y₁⟩)` as `mz` bits. -/
noncomputable def ipZ (qb mz : ℕ) (x y : BS (2 * (qb + 1))) : BS mz :=
  zbits mz (projF qb mz (IP (encFq qb x) (encFq qb y)))

lemma ipZ_comm (qb mz : ℕ) (x y : BS (2 * (qb + 1))) :
    ipZ qb mz x y = ipZ qb mz y x := by
  unfold ipZ; rw [IP_comm]

lemma minEnt_of_det {Ω α β : Type*} [Fintype Ω] [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] {P : Ω → ℝ} (hP : ∀ ω, 0 ≤ P ω) {X : Ω → α} {W : Ω → β} (f : β → α)
    (hf : ∀ ω, X ω = f (W ω)) {k : ℝ} (h : MinEnt P X k) : MinEnt P W k := by
  intro w
  refine le_trans ?_ (h (f w))
  unfold law
  exact sum_le_sum fun ω _ => by
    by_cases hw : W ω = w
    · rw [if_pos hw, if_pos (by rw [hf, hw])]
    · rw [if_neg hw]; split_ifs <;> linarith [hP ω]

/-- The inner product step is close to uniform given the slices of the other side. -/
theorem ipZ_dev (qb mz : ℕ) (h : mz ≤ qb + 1) {Ω γ : Type*} [Fintype Ω] [Fintype γ]
    [DecidableEq γ] {P : Ω → ℝ} (hP : ∀ ω, 0 ≤ P ω) {X : Ω → BS (2 * (qb + 1))} {V : Ω → γ}
    (g : γ → BS (2 * (qb + 1))) (hI : Indep P X V) {k1 k2 : ℝ} (hX : MinEnt P X k1)
    (hY : MinEnt P (fun ω => g (V ω)) k2) :
    dev P (fun ω => ipZ qb mz (X ω) (g (V ω))) V ≤
      (1 / 2) * ((2 : ℝ) ^ (mz : ℝ) * 2 ^ ((qb + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-((k1 + k2) / 2))) *
        mass P := by
  have hI' : Indep P (fun ω => encFq qb (X ω)) V := indep_comp (encFq qb) id hI
  have hX' : MinEnt P (fun ω => encFq qb (X ω)) k1 :=
    minEnt_of_det hP (encFq qb).symm (fun ω => by simp) hX
  have hY' : MinEnt P (fun ω => (fun c => encFq qb (g c)) (V ω)) k2 :=
    minEnt_of_det hP (encFq qb).symm (fun ω => by simp) hY
  have key := ipF_dev (projF qb mz) (projF_surj qb mz h) hP (fun c => encFq qb (g c)) hI' hX' hY'
  have hc : (Fintype.card (Fin mz → ZMod 2) : ℝ) = 2 ^ (mz : ℝ) := by
    rw [Real.rpow_natCast]; simp [Fintype.card_fun]
  have hcF : (Fintype.card (HField qb) : ℝ) = 2 ^ ((qb + 1 : ℕ) : ℝ) := by
    rw [Real.rpow_natCast, card_HField]; push_cast; ring
  rw [hc, hcF] at key
  refine le_trans ?_ key
  exact dev_out_le P _ V (zbits mz) (fun o' => equiv_fibre (zbits mz) o')

end Prob
