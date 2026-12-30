/-
# The inner product step on bit strings ([Li23, proof of Lemma 5.1], first step)

`V = IP(Enc(x₁), Enc(y₁))` reduced mod `M = 2^{10 m₀}` and read as `10` blocks of `m₀` bits,
where `x₁, y₁` are the first `2h` bits of `x, y`, `Enc` writes `2h` bits as an element of `F_n²`
(`n` the first prime above `2^h`). Since `X` is independent of `(Y, Y')`, `V` is close to uniform
given `(Y₁, Y₁')` (`ip_bits_dev`): this is `ip_dev_prob` with `dev_indep_extra`.
-/
import Pseudorandom.Li51.Tools
import Pseudorandom.LinExt.IP
import Pseudorandom.Condenser.Schedule
import Pseudorandom.CB.Concrete

open Finset Cnmc Cnmc.Explicit NMExt

namespace Prob

/-- The prime of the inner product: the prime of the choice `Pc` in `(2^h, 2^{h+1}]`. -/
def ipPrime (Pc : PrimeChoice) (h : ℕ) : ℕ+ := Pc.pnat h

instance ipPrime_fact (Pc : PrimeChoice) (h : ℕ) : Fact (ipPrime Pc h : ℕ).Prime := ⟨Pc.prime h⟩

/-- The modulus `M = 2^{10 m₀}`. -/
def ipMod (m0 : ℕ) : ℕ+ := ⟨2 ^ (10 * m0), by positivity⟩

/-- `2L` bits as an element of `F_n²`: the base-`n` digits of the number they write. -/
def encIP (n : ℕ+) {L : ℕ} (x : Bits L) : ZMod n × ZMod n :=
  ((bitsNat x : ZMod n), ((bitsNat x / n : ℕ) : ZMod n))

lemma encIP_injective (n : ℕ+) {L : ℕ} (hL : 2 ^ L ≤ (n : ℕ) ^ 2) :
    Function.Injective (encIP n (L := L)) := by
  intro x y hxy
  simp only [encIP, Prod.mk.injEq] at hxy
  obtain ⟨h1, h2⟩ := hxy
  rw [ZMod.natCast_eq_natCast_iff'] at h1 h2
  have hn : 0 < (n : ℕ) := n.pos
  have hx : bitsNat x / n < n := by
    rw [Nat.div_lt_iff_lt_mul hn]; have := bitsNat_lt x; nlinarith
  have hy : bitsNat y / n < n := by
    rw [Nat.div_lt_iff_lt_mul hn]; have := bitsNat_lt y; nlinarith
  rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at h2
  apply bitsNat_injective
  rw [← Nat.div_add_mod (bitsNat x) n, ← Nat.div_add_mod (bitsNat y) n, h1, h2]

lemma card_zmod_ipMod (m0 : ℕ) :
    Fintype.card (ZMod (ipMod m0 : ℕ)) = Fintype.card (Fin 10 → Bits m0) := by
  rw [ZMod.card]
  simp only [ipMod, PNat.mk_coe, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  rw [← pow_mul]; ring_nf

/-- Reading `ZMod M`, `M = 2^{10 m₀}`, as `10` blocks of `m₀` bits: the `10 m₀` binary digits of the
representative in `[0, M)` (digit `k` has weight `2^k`), cut into blocks by `finProdFinEquiv`. -/
@[irreducible] def ipEquiv (m0 : ℕ) : ZMod (ipMod m0 : ℕ) ≃ (Fin 10 → Bits m0) :=
  ((ZMod.finEquiv (2 ^ (10 * m0))).toEquiv.symm.trans finFunctionFinEquiv.symm).trans
    (((Equiv.arrowCongr finProdFinEquiv.symm finTwoEquiv)).trans (Equiv.curry _ _ _))

/-- The first step of the construction: `V = IP(Enc(x₁), Enc(y₁)) mod M`. -/
noncomputable def ipOut (Pc : PrimeChoice) (h m0 : ℕ) {d : ℕ} (x : Bits d) (y1 : Bits (2 * h)) : Fin 10 → Bits m0 :=
  ipEquiv m0 (redM (ipPrime Pc h) (ipMod m0)
    (IP (encIP (ipPrime Pc h) (prefixBits x : Bits (2 * h))) (encIP (ipPrime Pc h) y1)))

variable {Ω α β : Type} [Fintype Ω] [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- A map with fibres of size at most `2^c` loses at most `c` bits of min-entropy. -/
lemma minEnt_comp_fibre {γ δ : Type} [Fintype γ] [DecidableEq γ] [DecidableEq δ] {P : Ω → ℝ}
    (hP : ∀ ω, 0 ≤ P ω) {X : Ω → γ} {k c : ℝ} (g : γ → δ)
    (hg : ∀ y, ((univ.filter fun x => g x = y).card : ℝ) ≤ (2 : ℝ) ^ c) (hX : MinEnt P X k) :
    MinEnt P (fun ω => g (X ω)) (k - c) := by
  intro y
  rw [law_comp, ← sum_filter]
  calc ∑ x ∈ univ.filter (fun x => g x = y), law P X x
      ≤ ∑ _x ∈ univ.filter (fun x => g x = y), (2 : ℝ) ^ (-k) * mass P :=
        sum_le_sum fun x _ => hX x
    _ = ((univ.filter fun x => g x = y).card : ℝ) * ((2 : ℝ) ^ (-k) * mass P) := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ (2 : ℝ) ^ c * ((2 : ℝ) ^ (-k) * mass P) :=
        mul_le_mul_of_nonneg_right (hg y) (mul_nonneg (by positivity) (mass_nonneg hP))
    _ = _ := by rw [← mul_assoc, ← Real.rpow_add (by norm_num)]; ring_nf

lemma card_filter_inj_le {γ δ : Type} [Fintype γ] [DecidableEq δ] (g : γ → δ)
    (hg : Function.Injective g) (y : δ) :
    ((univ.filter fun x => g x = y).card : ℝ) ≤ (2 : ℝ) ^ (0 : ℝ) := by
  rw [Real.rpow_zero]
  have : (univ.filter fun x => g x = y).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    simp only [mem_filter] at ha hb
    exact hg (ha.2.trans hb.2.symm)
  exact_mod_cast this

lemma card_filter_prefix_le {d a : ℕ} (had : a ≤ d) (y : Bits a) :
    ((univ.filter fun x : Bits d => (prefixBits x : Bits a) = y).card : ℝ) ≤
      (2 : ℝ) ^ ((d : ℝ) - a) := by
  have h := card_prefix_fiber had y
  have h2 : ((univ.filter fun x : Bits d => (prefixBits x : Bits a) = y).card : ℝ) * 2 ^ a =
      2 ^ d := by exact_mod_cast h
  rw [Real.rpow_sub (by norm_num), Real.rpow_natCast, Real.rpow_natCast, le_div_iff₀ (by positivity),
    h2]

/-- **The inner product step.** If `X` and `Y` have min-entropy `k` and `A ⊥ B`, then `V` is close
to uniform given `(Y₁, Y₁')`. -/
theorem ip_bits_dev (Pc : PrimeChoice) (h m0 d : ℕ) {P : Ω → ℝ} (hP : ∀ ω, 0 ≤ P ω) {A : Ω → α} {B : Ω → β}
    (hI : Indep P A B) (xf : α → Bits d) (yf y'f : β → Bits d) (h2h : 2 * h ≤ d) {k : ℝ}
    (hX : MinEnt P (fun ω => xf (A ω)) k) (hY : MinEnt P (fun ω => yf (B ω)) k) :
    dev P (fun ω => ipOut Pc h m0 (xf (A ω)) (prefixBits (yf (B ω)) : Bits (2 * h)))
      (fun ω => ((prefixBits (yf (B ω)) : Bits (2 * h)), (prefixBits (y'f (B ω)) : Bits (2 * h)))) ≤
      (1 / 2) * (((ipMod m0 : ℕ) : ℝ) * (6 * Real.log (ipPrime Pc h : ℕ) + 6) * (ipPrime Pc h : ℕ) *
        (2 : ℝ) ^ (-((k - (d - 2 * h) + (k - (d - 2 * h))) / 2)) +
        ((ipMod m0 : ℕ) : ℝ) / (ipPrime Pc h : ℕ)) * mass P := by
  classical
  set n := ipPrime Pc h with hn
  have hn2 : 2 ^ (2 * h) ≤ (n : ℕ) ^ 2 := by
    have := Pc.gt h
    rw [pow_mul']; exact Nat.pow_le_pow_left this.le 2
  have henc := encIP_injective n hn2
  set Y1 : Ω → Bits (2 * h) := fun ω => prefixBits (yf (B ω)) with hY1
  set X1 : Ω → Bits (2 * h) := fun ω => prefixBits (xf (A ω)) with hX1
  -- the extra conditioning on `Y₁'` does not matter
  have hI' : Indep P (fun ω => xf (A ω)) (fun ω => (Y1 ω, (prefixBits (y'f (B ω)) : Bits (2 * h)))) :=
    indep_comp xf (fun b => ((prefixBits (yf b) : Bits (2 * h)), (prefixBits (y'f b) : Bits (2 * h))))
      hI
  rw [dev_indep_extra hP hI' (fun x y1 => ipOut Pc h m0 x y1)]
  -- the bijection at the output
  set R : Ω → ZMod (ipMod m0 : ℕ) := fun ω =>
    redM n (ipMod m0) (IP (encIP n (X1 ω)) (encIP n (Y1 ω))) with hR
  have h1 : dev P (fun ω => ipOut Pc h m0 (xf (A ω)) (Y1 ω)) Y1 ≤ dev P R Y1 := by
    refine dev_out_le P R Y1 (ipEquiv m0) fun r' => ?_
    have : (univ.filter fun r => ipEquiv m0 r = r').card = 1 := by
      rw [Finset.card_eq_one]; refine ⟨(ipEquiv m0).symm r', ?_⟩
      ext r; simp [Equiv.apply_eq_iff_eq_symm_apply]
    rw [this, Nat.cast_one, one_mul, card_zmod_ipMod]
  -- conditioning on `Enc(Y₁)` instead of `Y₁`
  have h2 : dev P R Y1 = dev P R (fun ω => encIP n (Y1 ω)) := by
    refine (dev_congr_cond P R (fun y => encIP n y) (Function.invFun (encIP n)) (fun _ => rfl)
      fun ω => ?_).symm
    exact (Function.leftInverse_invFun henc (Y1 ω)).symm
  -- the inner product extractor
  have hXe : MinEnt P (fun ω => encIP n (X1 ω)) (k - (d - 2 * h) - 0) :=
    minEnt_comp_fibre hP (encIP n) (card_filter_inj_le _ henc)
      (minEnt_comp_fibre hP (fun x : Bits d => (prefixBits x : Bits (2 * h)))
        (fun y => by exact_mod_cast card_filter_prefix_le h2h y) hX)
  have hYe : MinEnt P (fun ω => encIP n (Y1 ω)) (k - (d - 2 * h) - 0) :=
    minEnt_comp_fibre hP (encIP n) (card_filter_inj_le _ henc)
      (minEnt_comp_fibre hP (fun x : Bits d => (prefixBits x : Bits (2 * h)))
        (fun y => by exact_mod_cast card_filter_prefix_le h2h y) hY)
  rw [sub_zero] at hXe hYe
  have hIe : Indep P (fun ω => encIP n (X1 ω)) (fun ω => encIP n (Y1 ω)) :=
    indep_comp (fun x => encIP n (prefixBits x : Bits (2 * h)))
      (fun y => encIP n (prefixBits y : Bits (2 * h))) (indep_comp xf yf hI)
  have h3 := ip_dev_prob n (ipMod m0) hP hIe hXe hYe
  calc _ ≤ dev P R Y1 := h1
    _ = _ := h2
    _ ≤ _ := h3

end Prob
