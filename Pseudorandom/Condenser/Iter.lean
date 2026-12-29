/-
# Iterating the one-bit condenser

A fixed sequence of primes `q 0, q 1, …` gives the levels. The input `x : Bits L` is encoded
injectively into `𝔽_{q 0}^3`; at level `i` the edge `inp i s x ∈ 𝔽_{q i}^3` of the branch
`s : Fin i → Bool` is mapped to one of its two endpoints (`endpt`), which is encoded injectively into
`𝔽_{q (i+1)}^3`. After `I + 1` levels there are `2^{I+1}` rows `outRow I s x ∈ 𝔽_{q I}^2`.

`cond_iter` is the somewhere-condenser property: a selector `G` (a function of the input and of the
conditioning `Z`) picks a branch, or `none` on a set of small mass, and the row of the chosen branch
has probability at most `2^{-k (I+1)} w(z)` in the fibre `Z = z`. This is how [Zuckerman07] and
[BKSSW05] iterate the basic condenser, in the conditional form of `cond_step`.
-/
import Pseudorandom.Condenser.Step
import CnmcLean.Explicit.ExtFamily

open Finset

namespace Prob

open Cnmc Cnmc.Explicit

/-! ### Injective encodings -/

/-- `x ↦ (x mod q, ⌊x/q⌋ mod q, ⌊x/q²⌋)`, injective on `[0, q³)`. -/
def encF (q : ℕ) (x : ℕ) : ZMod q × ZMod q × ZMod q :=
  ((x % q : ℕ), ((x / q) % q : ℕ), (x / q / q : ℕ))

lemma encF_injOn {q : ℕ} (hq : 0 < q) {x y : ℕ} (hx : x < q ^ 3) (hy : y < q ^ 3)
    (h : encF q x = encF q y) : x = y := by
  haveI : NeZero q := ⟨hq.ne'⟩
  simp only [encF, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  have v1 := congrArg ZMod.val h1
  have v2 := congrArg ZMod.val h2
  have v3 := congrArg ZMod.val h3
  simp only [ZMod.val_natCast, Nat.mod_mod] at v1 v2 v3
  have hx3 : x / q / q < q := by
    rw [Nat.div_div_eq_div_mul, Nat.div_lt_iff_lt_mul (by positivity)]; nlinarith [hx]
  have hy3 : y / q / q < q := by
    rw [Nat.div_div_eq_div_mul, Nat.div_lt_iff_lt_mul (by positivity)]; nlinarith [hy]
  rw [Nat.mod_eq_of_lt hx3, Nat.mod_eq_of_lt hy3] at v3
  have ex := (Nat.div_add_mod x q).symm
  have ex' := (Nat.div_add_mod (x / q) q).symm
  have ey := (Nat.div_add_mod y q).symm
  have ey' := (Nat.div_add_mod (y / q) q).symm
  rw [ex, ey, ex', ey', v1, v2, v3]

/-- `(u, v) ↦ u + q v`, injective, below `q²`. -/
def valPair (q : ℕ) (u : ZMod q × ZMod q) : ℕ := u.1.val + q * u.2.val

lemma valPair_lt {q : ℕ} [NeZero q] (u : ZMod q × ZMod q) : valPair q u < q ^ 2 := by
  have h1 := ZMod.val_lt u.1; have h2 := ZMod.val_lt u.2
  simp only [valPair]; nlinarith

lemma valPair_injective {q : ℕ} [NeZero q] : Function.Injective (valPair q) := by
  intro u v h
  simp only [valPair] at h
  have h1 := ZMod.val_lt u.1; have h2 := ZMod.val_lt v.1
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have e1 : u.1.val = v.1.val := by
    have := congrArg (· % q) h; simp only [Nat.add_mul_mod_self_left] at this
    rwa [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at this
  have e2 : u.2.val = v.2.val := by
    rw [e1] at h; exact Nat.eq_of_mul_eq_mul_left hq (Nat.add_left_cancel h)
  exact Prod.ext (ZMod.val_injective q e1) (ZMod.val_injective q e2)

/-- A bit string as a number below `2^L`. -/
def bitsNat {L : ℕ} (x : Bits L) : ℕ := (finFunctionFinEquiv fun i => finTwoEquiv.symm (x i)).val

lemma bitsNat_lt {L : ℕ} (x : Bits L) : bitsNat x < 2 ^ L :=
  (finFunctionFinEquiv fun i => finTwoEquiv.symm (x i)).isLt

lemma bitsNat_injective {L : ℕ} : Function.Injective (bitsNat (L := L)) := by
  intro x y h
  have h' := Fin.ext h
  have := finFunctionFinEquiv.injective h'
  funext i
  have := congrFun this i
  exact finTwoEquiv.symm.injective this

/-! ### The levels -/

variable (q : ℕ → ℕ)

/-- One of the two endpoints of an edge: the line if `b`, the point otherwise. -/
def endpt {p : ℕ} (b : Bool) (e : ZMod p × ZMod p × ZMod p) : ZMod p × ZMod p :=
  if b then lnOf p e else ptOf p e

/-- The input edge at level `i` of the branch `s`. -/
def inp {L : ℕ} : (i : ℕ) → (Fin i → Bool) → Bits L → ZMod (q i) × ZMod (q i) × ZMod (q i)
  | 0, _, x => encF (q 0) (bitsNat x)
  | i + 1, s, x => encF (q (i + 1)) (valPair (q i) (endpt (s (Fin.last i)) (inp i (Fin.init s) x)))

/-- The output rows after the levels `0, …, I`. -/
def outRow {L : ℕ} (I : ℕ) (s : Fin (I + 1) → Bool) (x : Bits L) : ZMod (q I) × ZMod (q I) :=
  endpt (s (Fin.last I)) (inp q I (Fin.init s) x)

/-! ### Entropy through injective maps -/

variable {Ω ζ : Type} [Fintype Ω] [Fintype ζ] [DecidableEq ζ]

lemma law_inj_le {α β : Type} [DecidableEq α] [DecidableEq β] {Q : Ω → ℝ} (hQ : ∀ ω, 0 ≤ Q ω)
    {R : Ω → α} {Z : Ω → ζ} (f : α → β) {S : Set α} (hS : ∀ ω, R ω ∈ S) (hf : Set.InjOn f S)
    {B : ζ → ℝ} (hB0 : ∀ z, 0 ≤ B z) (hB : ∀ x z, law Q (fun ω => (R ω, Z ω)) (x, z) ≤ B z)
    (e : β) (z : ζ) : law Q (fun ω => (f (R ω), Z ω)) (e, z) ≤ B z := by
  by_cases h : ∃ ω, f (R ω) = e
  · obtain ⟨ω₀, hω₀⟩ := h
    have : law Q (fun ω => (f (R ω), Z ω)) (e, z) = law Q (fun ω => (R ω, Z ω)) (R ω₀, z) := by
      refine law_congr Q fun ω => ?_
      simp only [Prod.mk.injEq]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨hf (hS ω) (hS ω₀) (h1.trans hω₀.symm), h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨by rw [h1, hω₀], h2⟩
    rw [this]; exact hB _ _
  · push_neg at h
    have : law Q (fun ω => (f (R ω), Z ω)) (e, z) = 0 :=
      sum_eq_zero fun ω _ => by simp [h ω]
    rw [this]; exact hB0 z


/-! ### One more level -/

lemma fin3_cases (c : Fin 3) : c = 0 ∨ c = 1 ∨ c = 2 := by fin_cases c <;> simp

variable {q}

/-- The value of the condenser selector of `cond_step` on the branch `s`, at `(x, z)`. -/
noncomputable def cAt {L i : ℕ} (k1 : ℕ) (P : Ω → ℝ) (R : Ω → Bits L) (Z : Ω → ζ) (w : ζ → ℝ)
    (G : Bits L → ζ → Option (Fin i → Bool)) (s : Fin i → Bool) (x : Bits L) (z : ζ) : Fin 3 :=
  condSel (2 ^ k1) (fib P (fun ω => G (R ω) (Z ω)) (some s)) (fun ω => inp q i s (R ω)) Z w
    (inp q i s x) z

/-- The selector extended by one level, with `n = 2^{k1}` in `cond_step`. -/
noncomputable def selNext {L i : ℕ} (k1 : ℕ) (P : Ω → ℝ) (R : Ω → Bits L) (Z : Ω → ζ) (w : ζ → ℝ)
    (G : Bits L → ζ → Option (Fin i → Bool)) (x : Bits L) (z : ζ) : Option (Fin (i + 1) → Bool) :=
  match G x z with
  | none => none
  | some s =>
    if cAt (q := q) k1 P R Z w G s x z = 0 then some (Fin.snoc s false)
    else if cAt (q := q) k1 P R Z w G s x z = 1 then some (Fin.snoc s true) else none

lemma selNext_of_none {L i : ℕ} (k1 : ℕ) (P : Ω → ℝ) (R : Ω → Bits L) (Z : Ω → ζ) (w : ζ → ℝ)
    (G : Bits L → ζ → Option (Fin i → Bool)) {x : Bits L} {z : ζ} (h : G x z = none) :
    selNext (q := q) k1 P R Z w G x z = none := by
  unfold selNext; rw [h]

lemma selNext_of_some {L i : ℕ} (k1 : ℕ) (P : Ω → ℝ) (R : Ω → Bits L) (Z : Ω → ζ) (w : ζ → ℝ)
    (G : Bits L → ζ → Option (Fin i → Bool)) {x : Bits L} {z : ζ} {s : Fin i → Bool}
    (h : G x z = some s) :
    selNext (q := q) k1 P R Z w G x z =
      if cAt (q := q) k1 P R Z w G s x z = 0 then some (Fin.snoc s false)
      else if cAt (q := q) k1 P R Z w G s x z = 1 then some (Fin.snoc s true) else none := by
  unfold selNext; rw [h]

lemma fib_selNext {L i : ℕ} (k1 : ℕ) (P : Ω → ℝ) (R : Ω → Bits L) (Z : Ω → ζ) (w : ζ → ℝ)
    (G : Bits L → ζ → Option (Fin i → Bool)) (s : Fin i → Bool) (b : Bool) :
    fib P (fun ω => selNext (q := q) k1 P R Z w G (R ω) (Z ω)) (some (Fin.snoc s b)) =
      fib (fib P (fun ω => G (R ω) (Z ω)) (some s))
        (fun ω => cAt (q := q) k1 P R Z w G s (R ω) (Z ω)) (if b then 1 else 0) := by
  have hsn : ∀ b b' : Bool, (Fin.snoc s b : Fin (i + 1) → Bool) = Fin.snoc s b' ↔ b = b' := by
    intro b b'; constructor
    · intro h; simpa using congrFun h (Fin.last i)
    · rintro rfl; rfl
  funext ω
  simp only [fib]
  obtain ⟨g, hG⟩ : ∃ g, G (R ω) (Z ω) = g := ⟨_, rfl⟩
  rcases g with _ | s₀
  · simp [selNext_of_none k1 P R Z w G hG, hG]
  · simp only [selNext_of_some k1 P R Z w G hG, hG]
    by_cases hs : s₀ = s
    · subst hs
      rcases fin3_cases (cAt (q := q) k1 P R Z w G s₀ (R ω) (Z ω)) with hc | hc | hc <;>
        cases b <;> simp [hc, hsn]
    · have hne : ∀ b', (Fin.snoc s₀ b' : Fin (i + 1) → Bool) ≠ Fin.snoc s b := by
        intro b' h'; exact hs (by simpa using congrArg Fin.init h')
      have h2 : ¬ (some s₀ = some s) := by simpa using hs
      rw [if_neg h2, ite_self]
      split_ifs <;> simp_all

lemma mass_selNext_none {L i : ℕ} (k1 : ℕ) {P : Ω → ℝ} (hP : ∀ ω, 0 ≤ P ω) (R : Ω → Bits L)
    (Z : Ω → ζ) (w : ζ → ℝ) (G : Bits L → ζ → Option (Fin i → Bool)) :
    mass (fib P (fun ω => selNext (q := q) k1 P R Z w G (R ω) (Z ω)) none) ≤
      mass (fib P (fun ω => G (R ω) (Z ω)) none) + ∑ s : Fin i → Bool,
        mass (fib (fib P (fun ω => G (R ω) (Z ω)) (some s))
          (fun ω => cAt (q := q) k1 P R Z w G s (R ω) (Z ω)) 2) := by
  unfold mass
  rw [sum_comm, ← sum_add_distrib]
  refine sum_le_sum fun ω _ => ?_
  have h0 : ∀ s, 0 ≤ fib (fib P (fun ω => G (R ω) (Z ω)) (some s))
      (fun ω => cAt (q := q) k1 P R Z w G s (R ω) (Z ω)) 2 ω :=
    fun s => fib_nonneg (fib_nonneg hP _ _) _ _ ω
  obtain ⟨g, hG⟩ : ∃ g, G (R ω) (Z ω) = g := ⟨_, rfl⟩
  rcases g with _ | s₀
  · have : fib P (fun ω => selNext (q := q) k1 P R Z w G (R ω) (Z ω)) none ω = P ω := by
      simp [fib, selNext_of_none k1 P R Z w G hG]
    rw [this]
    have : fib P (fun ω => G (R ω) (Z ω)) none ω = P ω := by simp [fib, hG]
    rw [this]; linarith [sum_nonneg fun s (_ : s ∈ univ) => h0 s]
  · have e1 : fib P (fun ω => G (R ω) (Z ω)) none ω = 0 := by simp [fib, hG]
    rw [e1, zero_add]
    refine le_trans ?_ (single_le_sum (fun s _ => h0 s) (mem_univ s₀))
    simp only [fib, selNext_of_some k1 P R Z w G hG]
    rcases fin3_cases (cAt (q := q) k1 P R Z w G s₀ (R ω) (Z ω)) with hc | hc | hc <;>
      simp [hc, hG]

/-- One level of the iteration. -/
theorem iter_step {L i : ℕ} [Fact (q i).Prime] (β : ℝ) (hβ : 0 < β) (k0 k1 : ℕ)
    (hn1 : (q i : ℝ) ^ β ≤ (2 : ℝ) ^ k1) (hn2 : (2 : ℝ) ^ k1 ≤ (q i : ℝ) ^ (2 - β))
    {P : Ω → ℝ} (hP : ∀ ω, 0 ≤ P ω) (R : Ω → Bits L) (Z : Ω → ζ) (w : ζ → ℝ)
    (hw : ∀ z, law P Z z ≤ w z) (G : Bits L → ζ → Option (Fin i → Bool))
    (hG : ∀ s e z, law (fib P (fun ω => G (R ω) (Z ω)) (some s)) (fun ω => (inp q i s (R ω), Z ω))
      (e, z) ≤ (2 : ℝ) ^ (-(k0 : ℝ)) * w z) :
    (∀ (s : Fin (i + 1) → Bool) u z,
      law (fib P (fun ω => selNext (q := q) k1 P R Z w G (R ω) (Z ω)) (some s))
        (fun ω => (endpt (s (Fin.last i)) (inp q i (Fin.init s) (R ω)), Z ω)) (u, z) ≤
        (2 : ℝ) ^ (-(k1 : ℝ)) * w z) ∧
    mass (fib P (fun ω => selNext (q := q) k1 P R Z w G (R ω) (Z ω)) none) ≤
      mass (fib P (fun ω => G (R ω) (Z ω)) none) +
        2 ^ i * (ST_C * ((2 : ℝ) ^ k1) ^ (3 / 2 - ST_prime_field_eps β) *
          (2 : ℝ) ^ (-(k0 : ℝ)) * ∑ z, w z) := by
  set n : ℕ+ := ⟨2 ^ k1, by positivity⟩ with hn
  have hnR : ((n : ℕ) : ℝ) = (2 : ℝ) ^ k1 := by simp [hn]
  have hst := fun s : Fin i → Bool => cond_step (p := q i) β hβ n (by rw [hnR]; exact hn1)
    (by rw [hnR]; exact hn2) (fib_nonneg hP (fun ω => G (R ω) (Z ω)) (some s))
    (fun ω => inp q i s (R ω)) Z w (fun z => (law_fib_le hP _ _ Z z).trans (hw z)) (hG s)
  have hnk : (2 : ℕ) ^ k1 = (n : ℕ) := by simp [hn]
  have hdiv : ∀ z, w z / ((n : ℕ) : ℝ) = (2 : ℝ) ^ (-(k1 : ℝ)) * w z := by
    intro z; rw [hnR, Real.rpow_neg (by norm_num), Real.rpow_natCast]; ring
  refine ⟨fun s u z => ?_, ?_⟩
  · rw [← Fin.snoc_init_self s, fib_selNext, Fin.snoc_last, Fin.init_snoc]
    obtain ⟨h0, h1, -⟩ := hst (Fin.init s)
    cases s (Fin.last i)
    · have := h0 u z; rw [hdiv] at this; simpa [endpt, hn, cAt] using this
    · have := h1 u z; rw [hdiv] at this; simpa [endpt, hn, cAt] using this
  · refine (mass_selNext_none k1 hP R Z w G).trans (add_le_add le_rfl ?_)
    have hb : ∀ s : Fin i → Bool, mass (fib (fib P (fun ω => G (R ω) (Z ω)) (some s))
        (fun ω => cAt (q := q) k1 P R Z w G s (R ω) (Z ω)) 2) ≤
        ST_C * ((2 : ℝ) ^ k1) ^ (3 / 2 - ST_prime_field_eps β) * (2 : ℝ) ^ (-(k0 : ℝ)) *
          ∑ z, w z := by
      intro s
      have := (hst s).2.2
      rw [hnR] at this; exact this
    refine (sum_le_sum fun s _ => hb s).trans_eq ?_
    rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring

/-! ### All the levels -/

/-- The only branch before level `0`. -/
def noBranch : Fin 0 → Bool := fun i => i.elim0

/-- The bound on the bad mass after the levels `0, …, I-1`. -/
noncomputable def iterErr (β : ℝ) (k : ℕ → ℕ) (W : ℝ) (I : ℕ) : ℝ :=
  ∑ i ∈ range I, 2 ^ i * (ST_C * ((2 : ℝ) ^ k (i + 1)) ^ (3 / 2 - ST_prime_field_eps β) *
    (2 : ℝ) ^ (-(k i : ℝ)) * W)

/-- The iteration up to level `I`, stated at the inputs of level `I`. -/
theorem iter_inp {L : ℕ} (hq : ∀ i, (q i).Prime) (h0 : 2 ^ L ≤ q 0 ^ 3)
    (hqq : ∀ i, q i ^ 2 ≤ q (i + 1) ^ 3) (β : ℝ) (hβ : 0 < β) (k : ℕ → ℕ) {P : Ω → ℝ}
    (hP : ∀ ω, 0 ≤ P ω) (R : Ω → Bits L) (Z : Ω → ζ) (w : ζ → ℝ) (hw : ∀ z, law P Z z ≤ w z)
    (hR : ∀ x z, law P (fun ω => (R ω, Z ω)) (x, z) ≤ (2 : ℝ) ^ (-(k 0 : ℝ)) * w z) :
    ∀ I, (∀ i < I, (q i : ℝ) ^ β ≤ (2 : ℝ) ^ k (i + 1) ∧
      (2 : ℝ) ^ k (i + 1) ≤ (q i : ℝ) ^ (2 - β)) →
    ∃ G : Bits L → ζ → Option (Fin I → Bool),
      (∀ s e z, law (fib P (fun ω => G (R ω) (Z ω)) (some s)) (fun ω => (inp q I s (R ω), Z ω))
        (e, z) ≤ (2 : ℝ) ^ (-(k I : ℝ)) * w z) ∧
      mass (fib P (fun ω => G (R ω) (Z ω)) none) ≤ iterErr β k (∑ z, w z) I := by
  have hw0 : ∀ z, 0 ≤ w z := fun z => (law_nonneg hP Z z).trans (hw z)
  intro I
  induction I with
  | zero =>
    intro _
    refine ⟨fun _ _ => some noBranch, fun s e z => ?_, ?_⟩
    · have hs : s = noBranch := Subsingleton.elim _ _
      subst hs
      have hfib : fib P (fun ω => (fun (_ : Bits L) (_ : ζ) => some noBranch)
          (R ω) (Z ω)) (some noBranch) = P := by funext ω; simp [fib]
      rw [hfib]
      have hq0 : 0 < q 0 := (hq 0).pos
      exact law_inj_le hP (fun x : Bits L => encF (q 0) (bitsNat x)) (S := Set.univ)
        (fun _ => trivial)
        (fun x _ y _ h => bitsNat_injective (encF_injOn hq0 ((bitsNat_lt x).trans_le h0)
          ((bitsNat_lt y).trans_le h0) h))
        (fun z => mul_nonneg (by positivity) (hw0 z)) hR e z
    · have : fib P (fun ω => (fun (_ : Bits L) (_ : ζ) => some noBranch)
          (R ω) (Z ω)) none = fun _ => 0 := by funext ω; simp [fib]
      rw [this]; simp [mass, iterErr]
  | succ I ih =>
    intro hI
    obtain ⟨G, hG1, hG2⟩ := ih fun i hi => hI i (by omega)
    haveI : Fact (q I).Prime := ⟨hq I⟩
    haveI : NeZero (q I) := ⟨(hq I).ne_zero⟩
    obtain ⟨hs1, hs2⟩ := iter_step (q := q) β hβ (k I) (k (I + 1)) (hI I (by omega)).1
      (hI I (by omega)).2 hP R Z w hw G hG1
    refine ⟨selNext (q := q) (k (I + 1)) P R Z w G, fun s e z => ?_, ?_⟩
    · have hqI : 0 < q (I + 1) := (hq (I + 1)).pos
      exact law_inj_le (fib_nonneg hP _ _)
        (fun u => encF (q (I + 1)) (valPair (q I) u)) (S := Set.univ) (fun _ => trivial)
        (fun u _ v _ h => valPair_injective (encF_injOn hqI ((valPair_lt u).trans_le (hqq I))
          ((valPair_lt v).trans_le (hqq I)) h))
        (fun z => mul_nonneg (by positivity) (hw0 z)) (hs1 s) e z
    · refine hs2.trans ?_
      rw [iterErr, sum_range_succ, ← iterErr]
      exact add_le_add hG2 le_rfl

/-- **The iterated somewhere condenser.** With primes `q i` (`2^L ≤ q 0 ^ 3`,
`q i ^ 2 ≤ q (i+1) ^ 3`) and entropies `k i` with `q i ^ β ≤ 2^{k (i+1)} ≤ q i ^ {2-β}`: if the
input has probability at most `2^{-k 0} w(z)` in each fibre `Z = z` (and `w` bounds the fibre
masses), a selector `G` picks a row whose probability is at most `2^{-k (I+1)} w(z)` in each fibre,
except on a set of mass at most `iterErr β k (Σ w) (I+1)`. -/
theorem cond_iter {L : ℕ} (hq : ∀ i, (q i).Prime) (h0 : 2 ^ L ≤ q 0 ^ 3)
    (hqq : ∀ i, q i ^ 2 ≤ q (i + 1) ^ 3) (β : ℝ) (hβ : 0 < β) (k : ℕ → ℕ) (I : ℕ)
    (hk : ∀ i ≤ I, (q i : ℝ) ^ β ≤ (2 : ℝ) ^ k (i + 1) ∧ (2 : ℝ) ^ k (i + 1) ≤ (q i : ℝ) ^ (2 - β))
    {P : Ω → ℝ} (hP : ∀ ω, 0 ≤ P ω) (R : Ω → Bits L) (Z : Ω → ζ) (w : ζ → ℝ)
    (hw : ∀ z, law P Z z ≤ w z)
    (hR : ∀ x z, law P (fun ω => (R ω, Z ω)) (x, z) ≤ (2 : ℝ) ^ (-(k 0 : ℝ)) * w z) :
    ∃ G : Bits L → ζ → Option (Fin (I + 1) → Bool),
      (∀ s u z, law (fib P (fun ω => G (R ω) (Z ω)) (some s)) (fun ω => (outRow q I s (R ω), Z ω))
        (u, z) ≤ (2 : ℝ) ^ (-(k (I + 1) : ℝ)) * w z) ∧
      mass (fib P (fun ω => G (R ω) (Z ω)) none) ≤ iterErr β k (∑ z, w z) (I + 1) := by
  obtain ⟨G, hG1, hG2⟩ := iter_inp hq h0 hqq β hβ k hP R Z w hw hR I fun i hi => hk i hi.le
  haveI : Fact (q I).Prime := ⟨hq I⟩
  obtain ⟨hs1, hs2⟩ := iter_step (q := q) β hβ (k I) (k (I + 1)) (hk I le_rfl).1 (hk I le_rfl).2
    hP R Z w hw G hG1
  refine ⟨selNext (q := q) (k (I + 1)) P R Z w G, fun s u z => hs1 s u z, ?_⟩
  refine hs2.trans ?_
  rw [iterErr, sum_range_succ, ← iterErr]
  exact add_le_add hG2 le_rfl

end Prob
