/-
# Leakage: security with leakage follows from security without leakage (Proposition A.5)

If a code is `(2q+1, ε)`-secure against the strong or the super-strong oracle, then it is
`(q, λ, 2^λ ε)`-leakage-secure. The reduction guesses all the leakage, and it verifies the guess with
tampering queries (*checks*), whose answer is `same` if and only if the guess is correct so far.

The proof follows the paper.
-/
import CnmcLean.Leakage.Def
import CnmcLean.Oracles

open Classical

namespace Paper

noncomputable section

variable {t : ℕ} {Sg : Fin t → Type} {M : Type}

/-! ### The reduction -/

/-- A record `(i, g, y)`: the reduction has answered the leakage query `(i, g)` with `y`. -/
structure LeakRecord (Sg : Fin t → Type) where
  i : Fin t
  l : ℕ
  g : Sg i → Bits l
  y : Bits l

/-- The record is correct for `γ`: `g(γ_i) = y`. -/
def LeakRecord.Correct (r : LeakRecord Sg) (γ : Word Sg) : Prop := r.g (γ r.i) = r.y

/-- A function `π_i : Σ_i → Σ_i` without fixed points. -/
def moveAway [∀ i, Nontrivial (Sg i)] (i : Fin t) (x : Sg i) : Sg i := (exists_ne x).choose

lemma moveAway_ne [∀ i, Nontrivial (Sg i)] (i : Fin t) (x : Sg i) : moveAway i x ≠ x :=
  (exists_ne x).choose_spec

/-- The check `h^R`: the function `h^R_i` maps `x` to `x` if `g(x) = y` for all records
`(i, g, y) ∈ R` on the state `i`, and to `π_i(x)` otherwise. -/
def check [∀ i, Nontrivial (Sg i)] (R : List (LeakRecord Sg)) : Tampering Sg := fun i x =>
  if ∀ r ∈ R, ∀ h : r.i = i, r.g (h ▸ x) = r.y then x else moveAway i x

/-- `h^R(γ) = γ` if and only if all the records are correct. -/
lemma check_apply_eq_iff [∀ i, Nontrivial (Sg i)] (R : List (LeakRecord Sg)) (γ : Word Sg) :
    (check R).apply γ = γ ↔ ∀ r ∈ R, r.Correct γ := by
  constructor
  · intro h r hr
    have h1 : check R r.i (γ r.i) = γ r.i := congrFun h r.i
    unfold check at h1
    split_ifs at h1 with h2
    · exact h2 r hr rfl
    · exact absurd h1 (moveAway_ne _ _)
  · intro h
    funext i
    refine ite_eq_left fun r hr hi => ?_
    subst hi
    exact h r hr

/-- The string `0^λ`. -/
def zeros (lam : ℕ) : Bits lam := fun _ => false

/-- The output of the algorithm if all the answers are `⊥`. The reduction continues in this way when
it has received `⊥`. -/
def LeakAlgorithm.runDead {Out : Type} : {q lam : ℕ} → LeakAlgorithm Sg M Out q lam → Out
  | _, _, .output o => o
  | _, _, .tamper _ next => (next .bot).runDead
  | _, _, .leak _ _ _ next => (next none).runDead

/-- The reduction, as long as the flag is alive. `Y` is the part of the guess that has not been used
yet, and `R` is the list of the records.
* On a leakage query it answers with the next bits of `Y`, and it adds a record.
* On a tampering query it checks, and it stops with output `0` if the answer is not `same`. Then it
  asks the query. If the answer is `⊥`, it answers `⊥` to all the later queries.
* At the end it checks, and it outputs `0` if the answer is not `same` or if the rest of `Y` is not
  `0⋯0`. -/
def LeakAlgorithm.reduce [∀ i, Nontrivial (Sg i)] : {q lam : ℕ} → LeakAlgorithm Sg M Bool q lam →
    Bits lam → List (LeakRecord Sg) → Algorithm (Tampering Sg) (Answer Sg M) Bool (2 * q + 1)
  | _, lam, .output β, Y, R => .query (check R) fun
      | .same => .output (β && decide (Y = zeros lam))
      | _ => .output false
  | _, lam, .tamper f next, Y, R => .query (check R) fun
      | .same => .query f fun
          | .bot => .output ((next .bot).runDead && decide (Y = zeros lam))
          | a => (next a).reduce Y R
      | _ => .output false
  | _, _, .leak (lam := lam) i l g next, Y, R =>
      (next (some fun j => Y (Fin.castAdd lam j))).reduce (fun j => Y (Fin.natAdd l j))
        (⟨i, l, g, fun j => Y (Fin.castAdd lam j)⟩ :: R)

/-! ### The coupling -/

/-- `Y*(γ)`: the answers different from `⊥` to the leakage queries in the real run, padded with
zeros to `λ` bits. -/
def LeakAlgorithm.realLeak {Out : Type} (O : Flag → Tampering Sg → Answer Sg M × Flag)
    (γ : Word Sg) : {q lam : ℕ} → LeakAlgorithm Sg M Out q lam → Flag → Bits lam
  | _, lam, _, .dead => zeros lam
  | _, lam, .output _, .alive => zeros lam
  | _, _, .tamper f next, .alive => (next (O .alive f).1).realLeak O γ (O .alive f).2
  | _, _, .leak i _ g next, .alive =>
      Fin.append (g (γ i)) ((next (some (g (γ i)))).realLeak O γ .alive)

/-- When the flag is dead, all the answers are `⊥`. -/
lemma LeakAlgorithm.run_dead {Out : Type} (kind : Kind) (Dec : Word Sg → Option M) (μ₀ μ₁ : M)
    (γ : Word Sg) {q lam : ℕ} (a : LeakAlgorithm Sg M Out q lam) :
    a.run (oracle kind Dec μ₀ μ₁ γ) γ .dead = a.runDead := by
  induction a with
  | output o => rfl
  | tamper f next ih => exact ih _
  | leak i l g next ih => exact ih _

/-- Fact (F2): while the flag is alive, a check is answered with `same`, and the flag stays alive, if
all the records are correct. -/
lemma oracle_check_correct [∀ i, Nontrivial (Sg i)] (kind : Kind) (Dec : Word Sg → Option M)
    (μ₀ μ₁ : M) (γ : Word Sg) {R : List (LeakRecord Sg)} (hR : ∀ r ∈ R, r.Correct γ) :
    oracle kind Dec μ₀ μ₁ γ .alive (check R) = (.same, .alive) :=
  ite_eq_left ((check_apply_eq_iff R γ).2 hR)

/-- For the strong and the super-strong oracle, the answer to a query that changes `γ` is not
`same`. -/
lemma oracle_ne_same {kind : Kind} (hk : kind ≠ .weak) (Dec : Word Sg → Option M) (μ₀ μ₁ : M)
    (γ : Word Sg) {f : Tampering Sg} (hf : f.apply γ ≠ γ) :
    (oracle kind Dec μ₀ μ₁ γ .alive f).1 ≠ .same := by
  simp only [oracle, ite_eq_right hf]
  cases Dec (f.apply γ) with
  | none => simp
  | some μ => cases kind <;> simp_all [lastStep]

/-- Fact (F2), the other direction: if a record is wrong, then the answer to a check is not `same`,
for the strong and the super-strong oracle. -/
lemma oracle_check_wrong [∀ i, Nontrivial (Sg i)] {kind : Kind} (hk : kind ≠ .weak)
    (Dec : Word Sg → Option M) (μ₀ μ₁ : M) (γ : Word Sg) {R : List (LeakRecord Sg)}
    (hR : ¬ ∀ r ∈ R, r.Correct γ) : (oracle kind Dec μ₀ μ₁ γ .alive (check R)).1 ≠ .same :=
  oracle_ne_same hk Dec μ₀ μ₁ γ fun h => hR ((check_apply_eq_iff R γ).1 h)

/-- Case 2 of the coupling: if a record is wrong, then the reduction outputs `0`, because its next
query is a check. -/
lemma LeakAlgorithm.run_reduce_wrong [∀ i, Nontrivial (Sg i)] {kind : Kind} (hk : kind ≠ .weak)
    (Dec : Word Sg → Option M) (μ₀ μ₁ : M) (γ : Word Sg) {q lam : ℕ}
    (a : LeakAlgorithm Sg M Bool q lam) (Y : Bits lam) (R : List (LeakRecord Sg))
    (hR : ¬ ∀ r ∈ R, r.Correct γ) :
    (a.reduce Y R).run (oracle kind Dec μ₀ μ₁ γ) .alive = false := by
  induction a generalizing R with
  | output β =>
    have h := oracle_check_wrong hk Dec μ₀ μ₁ γ hR
    -- `h` says that the answer is not `same`
    simp only [reduce, Algorithm.run]
  | tamper f next ih =>
    have h := oracle_check_wrong hk Dec μ₀ μ₁ γ hR
    -- `h` says that the answer is not `same`
    simp only [reduce, Algorithm.run]
  | leak i l g next ih =>
    exact ih _ _ _ fun h => hR fun r hr => h r (List.mem_cons_of_mem _ hr)

/-- **The coupling.** For every `γ`, the reduction with the guess `Y` outputs the bit of the real run
if `Y = Y*(γ)`, and `0` otherwise. -/
lemma LeakAlgorithm.run_reduce [∀ i, Nontrivial (Sg i)] {kind : Kind} (hk : kind ≠ .weak)
    (Dec : Word Sg → Option M) (μ₀ μ₁ : M) (γ : Word Sg) {q lam : ℕ}
    (a : LeakAlgorithm Sg M Bool q lam) (Y : Bits lam) (R : List (LeakRecord Sg))
    (hR : ∀ r ∈ R, r.Correct γ) :
    (a.reduce Y R).run (oracle kind Dec μ₀ μ₁ γ) .alive =
      (a.run (oracle kind Dec μ₀ μ₁ γ) γ .alive &&
        decide (Y = a.realLeak (oracle kind Dec μ₀ μ₁ γ) γ .alive)) := by
  induction a generalizing R with
  | output β => simp only [reduce, Algorithm.run, oracle_check_correct kind Dec μ₀ μ₁ γ hR]; rfl
  | tamper f next ih =>
    have h0 : decide (Y = (LeakAlgorithm.tamper f next).realLeak (oracle kind Dec μ₀ μ₁ γ) γ .alive) =
        decide (Y = (next (oracle kind Dec μ₀ μ₁ γ .alive f).1).realLeak (oracle kind Dec μ₀ μ₁ γ) γ
          (oracle kind Dec μ₀ μ₁ γ .alive f).2) := decide_eq_decide.2 Iff.rfl
    rw [h0]
    simp only [reduce, Algorithm.run, oracle_check_correct kind Dec μ₀ μ₁ γ hR, run]
    -- the flag is dead after the query if and only if the answer is `⊥`
    have hflag : oracle kind Dec μ₀ μ₁ γ .alive f = (.bot, .dead) ∨
        ∃ ans, ans ≠ .bot ∧ oracle kind Dec μ₀ μ₁ γ .alive f = (ans, .alive) := by
      simp only [oracle]
      split_ifs
      · exact .inr ⟨_, by simp, rfl⟩
      · cases Dec (f.apply γ) with
        | none => exact .inl rfl
        | some μ =>
          refine .inr ⟨_, ?_, rfl⟩
          cases kind <;> simp only [lastStep] <;> (try split_ifs) <;> simp
    rcases hflag with h | ⟨ans, h1, h⟩
    · simp only [h, Algorithm.run, run_dead]
      cases next .bot <;> rfl
    · simp only [h]
      cases ans with
      | bot => exact absurd rfl h1
      | same => exact ih _ _ _ hR
      | codeword γ' => exact ih _ _ _ hR
      | message μ => exact ih _ _ _ hR
  | @leak q lam i l g next ih =>
    by_cases hy : g (γ i) = fun j => Y (Fin.castAdd lam j)
    · -- the simulated answer is the real one
      have h1 := ih (some (g (γ i))) (fun j => Y (Fin.natAdd l j)) (⟨i, l, g, g (γ i)⟩ :: R)
        (by simpa [LeakRecord.Correct] using hR)
      have h2 : (fun j => Y (Fin.natAdd l j)) =
          (next (some (g (γ i)))).realLeak (oracle kind Dec μ₀ μ₁ γ) γ .alive ↔
          Y = (LeakAlgorithm.leak i l g next).realLeak (oracle kind Dec μ₀ μ₁ γ) γ .alive := by
        constructor
        · intro h
          funext j
          refine Fin.addCases (fun j => ?_) (fun j => ?_) j
          · rw [realLeak, Fin.append_left, hy]
          · rw [realLeak, Fin.append_right, ← h]
        · intro h
          funext j
          rw [h, realLeak, Fin.append_right]
      rw [reduce, ← hy, h1]
      exact congrArg _ (decide_eq_decide.2 h2)
    · -- the simulated answer is wrong
      have h1 := (next (some fun j => Y (Fin.castAdd lam j))).run_reduce_wrong hk Dec μ₀ μ₁ γ
        (fun j => Y (Fin.natAdd l j)) (⟨i, l, g, fun j => Y (Fin.castAdd lam j)⟩ :: R)
        (fun h => hy (h _ List.mem_cons_self))
      have h2 : Y ≠ (LeakAlgorithm.leak i l g next).realLeak (oracle kind Dec μ₀ μ₁ γ) γ .alive := by
        intro h
        refine hy (funext fun j => ?_)
        rw [h, realLeak, Fin.append_left]
      rw [decide_eq_false h2, Bool.and_false]
      exact h1

/-! ### The probabilities -/

/-- The reduction: sample the coins of `A` and the guess `Y`. -/
def LeakAdversary.reduce [∀ i, Nontrivial (Sg i)] {q lam : ℕ} (A : LeakAdversary Sg M q lam) :
    Adversary Sg M (2 * q + 1) := fun μ₀ μ₁ => do
  let a ← A μ₀ μ₁
  let Y ← unif (Finset.univ : Finset (Bits lam)) Finset.univ_nonempty
  return a.reduce Y []

lemma LeakTamper_eq {q lam : ℕ} (kind : Kind) (C : Code Sg M)
    (A : LeakAdversary Sg M q lam) (μ₀ μ₁ : M) (b : Bool) :
    LeakTamper kind C A μ₀ μ₁ b = (A μ₀ μ₁).bind fun a =>
      (C.Enc (if b then μ₁ else μ₀)).bind
        fun γ => PMF.pure (a.run (oracle kind C.Dec μ₀ μ₁ γ) γ .alive) := by
  unfold LeakTamper
  change (C.Enc _).bind (fun γ => (A μ₀ μ₁).bind fun a => PMF.pure _) = _
  rw [PMF.bind_comm]

/-- For a uniform `Y` and a fixed `y`: `Pr[β ∧ Y = y] = 2^{-λ} β`. -/
lemma unif_guess (lam : ℕ) (β : Bool) (y : Bits lam) :
    ((unif (Finset.univ : Finset (Bits lam)) Finset.univ_nonempty).bind
      fun Y => PMF.pure (β && decide (Y = y))) true =
      ((2 : ENNReal) ^ lam)⁻¹ * (PMF.pure β : PMF Bool) true := by
  rw [PMF.bind_apply, tsum_eq_single y]
  · simp [unif_apply]
  · intro Y hY
    simp [hY]

/-- `Pr[Tamper_Â(μ₀, μ₁, b) = 1] = 2^{-λ} Pr[LeakTamper_A(μ₀, μ₁, b) = 1]`. -/
lemma Tamper_reduce [∀ i, Nontrivial (Sg i)] {kind : Kind} (hk : kind ≠ .weak) (C : Code Sg M)
    {q lam : ℕ} (A : LeakAdversary Sg M q lam) (μ₀ μ₁ : M) (b : Bool) :
    Tamper kind C A.reduce μ₀ μ₁ b true =
      ((2 : ENNReal) ^ lam)⁻¹ * LeakTamper kind C A μ₀ μ₁ b true := by
  have h1 : Tamper kind C A.reduce μ₀ μ₁ b = (A μ₀ μ₁).bind fun a =>
      (C.Enc (if b then μ₁ else μ₀)).bind fun γ =>
        (unif (Finset.univ : Finset (Bits lam)) Finset.univ_nonempty).bind fun Y =>
          PMF.pure (a.run (oracle kind C.Dec μ₀ μ₁ γ) γ .alive &&
            decide (Y = a.realLeak (oracle kind C.Dec μ₀ μ₁ γ) γ .alive)) := by
    rw [Tamper_eq]
    change ((A μ₀ μ₁).bind fun a => (unif _ _).bind fun Y => PMF.pure (a.reduce Y [])).bind _ = _
    rw [PMF.bind_bind]
    refine congrArg _ (funext fun a => ?_)
    rw [PMF.bind_bind]
    simp only [PMF.pure_bind]
    refine (PMF.bind_comm _ _ _).trans ?_
    refine congrArg (PMF.bind _) (funext fun γ => congrArg (PMF.bind _) (funext fun Y => ?_))
    exact congrArg PMF.pure (LeakAlgorithm.run_reduce hk C.Dec μ₀ μ₁ γ a Y [] (by simp))
  rw [h1, LeakTamper_eq, PMF.bind_apply, PMF.bind_apply, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun a => ?_
  rw [PMF.bind_apply, PMF.bind_apply, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left,
    ← ENNReal.tsum_mul_left]
  refine tsum_congr fun γ => ?_
  rw [unif_guess]
  ring

/-- **Proposition A.5.** If the code is `(2q+1, ε)`-secure against the strong or the
super-strong oracle, then it is `(q, λ, 2^λ ε)`-leakage-secure against the same oracle. -/
theorem Code.IsSecure.leakage [∀ i, Nontrivial (Sg i)] {C : Code Sg M} {kind : Kind}
    (hk : kind ≠ .weak) {q : ℕ} {ε : ℝ} (h : C.IsSecure kind (2 * q + 1) ε) (lam : ℕ) :
    C.IsLeakageSecure kind q lam (2 ^ lam * ε) := by
  intro μ₀ μ₁ hne A
  have h1 := h μ₀ μ₁ hne A.reduce
  unfold Code.advantage at h1
  rw [Tamper_reduce hk, Tamper_reduce hk, ENNReal.toReal_mul, ENNReal.toReal_mul, ← mul_sub,
    abs_mul, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat,
    abs_of_nonneg (by positivity), inv_mul_le_iff₀ (by positivity)] at h1
  exact h1

/-! ### Relations between the oracles, and smaller parameters -/

/-- The algorithm that applies `g` to every answer of the non-malleability oracle, and continues as
`a`. It does not change the leakage queries. -/
def LeakAlgorithm.simulate {Out : Type} (g : Answer Sg M → Answer Sg M) :
    {q lam : ℕ} → LeakAlgorithm Sg M Out q lam → LeakAlgorithm Sg M Out q lam
  | _, _, .output o => .output o
  | _, _, .tamper f next => .tamper f fun a => (next (g a)).simulate g
  | _, _, .leak i l u next => .leak i l u fun a => (next a).simulate g

lemma LeakAlgorithm.run_simulate {Out : Type} (g : Answer Sg M → Answer Sg M)
    (O O' : Flag → Tampering Sg → Answer Sg M × Flag) (γ : Word Sg)
    (h : ∀ s f, O' s f = (g (O s f).1, (O s f).2)) {q lam : ℕ}
    (a : LeakAlgorithm Sg M Out q lam) (s : Flag) : (a.simulate g).run O γ s = a.run O' γ s := by
  induction a generalizing s with
  | output o => rfl
  | tamper f next ih => simp only [simulate, run, h]; exact ih _ _
  | leak i l u next ih => simp only [simulate, run]; exact ih _ _

/-- Simulation of one oracle with another one. -/
lemma Code.IsLeakageSecure.of_simulate {C : Code Sg M} {kind kind' : Kind} {q lam : ℕ} {ε : ℝ}
    (h : C.IsLeakageSecure kind q lam ε) (g : M → M → Answer Sg M → Answer Sg M)
    (hg : ∀ μ₀ μ₁ γ s f, oracle kind' C.Dec μ₀ μ₁ γ s f =
      (g μ₀ μ₁ (oracle kind C.Dec μ₀ μ₁ γ s f).1, (oracle kind C.Dec μ₀ μ₁ γ s f).2)) :
    C.IsLeakageSecure kind' q lam ε := by
  intro μ₀ μ₁ hne A
  have key : ∀ b, LeakTamper kind C (fun m m' => (A m m').map fun a => a.simulate (g m m')) μ₀ μ₁ b =
      LeakTamper kind' C A μ₀ μ₁ b := by
    intro b
    rw [LeakTamper_eq, LeakTamper_eq, PMF.bind_map]
    refine congrArg (PMF.bind _) (funext fun a => congrArg (PMF.bind _) (funext fun γ =>
      congrArg PMF.pure ?_))
    exact LeakAlgorithm.run_simulate (g μ₀ μ₁) _ _ γ (hg μ₀ μ₁ γ) a .alive
  unfold Code.leakAdvantage
  rw [← key, ← key]
  exact h μ₀ μ₁ hne _

/-- Remark 2.4 with leakage: super-strong security implies strong security. -/
theorem Code.IsLeakageSecure.strong {C : Code Sg M} {q lam : ℕ} {ε : ℝ}
    (h : C.IsLeakageSecure .superStrong q lam ε) : C.IsLeakageSecure .strong q lam ε := by
  refine h.of_simulate (fun _ _ a => match a with
    | .codeword γ => match C.Dec γ with
      | none => .bot
      | some μ => .message μ
    | a => a) fun μ₀ μ₁ γ s f => ?_
  cases s with
  | dead => rfl
  | alive =>
    simp only [oracle]
    split_ifs
    · rfl
    · cases hD : C.Dec (f.apply γ) with
      | none => rfl
      | some μ => simp [lastStep, hD]

/-- Remark 2.4 with leakage: strong security implies weak security. -/
theorem Code.IsLeakageSecure.weak {C : Code Sg M} {q lam : ℕ} {ε : ℝ}
    (h : C.IsLeakageSecure .strong q lam ε) : C.IsLeakageSecure .weak q lam ε := by
  refine h.of_simulate (fun μ₀ μ₁ a => match a with
    | .message μ => if μ = μ₀ ∨ μ = μ₁ then .same else .message μ
    | a => a) fun μ₀ μ₁ γ s f => ?_
  cases s with
  | dead => rfl
  | alive =>
    simp only [oracle]
    split_ifs
    · rfl
    · cases hD : C.Dec (f.apply γ) with
      | none => rfl
      | some μ => simp [lastStep]

/-- An algorithm with bounds `q`, `λ` is also one with larger bounds. In particular, the bounds in
the type `LeakAlgorithm` are upper bounds. -/
def LeakAlgorithm.weaken {Out : Type} : {q lam : ℕ} → LeakAlgorithm Sg M Out q lam →
    (q' lam' : ℕ) → q ≤ q' → lam ≤ lam' → LeakAlgorithm Sg M Out q' lam'
  | _, _, .output o, _, _, _, _ => .output o
  | _, _, .tamper f next, q' + 1, lam', h, h' =>
      .tamper f fun a => (next a).weaken q' lam' (Nat.le_of_succ_le_succ h) h'
  | _, _, .leak i l g next, q', lam', h, h' =>
      (show l + (lam' - l) = lam' by omega) ▸
        .leak i l g fun a => (next a).weaken q' (lam' - l) h (by omega)

lemma LeakAlgorithm.run_cast {Out : Type} (O : Flag → Tampering Sg → Answer Sg M × Flag)
    (γ : Word Sg) {q lam lam' : ℕ} (e : lam = lam') (a : LeakAlgorithm Sg M Out q lam) (s : Flag) :
    (e ▸ a : LeakAlgorithm Sg M Out q lam').run O γ s = a.run O γ s := by
  subst e; rfl

lemma LeakAlgorithm.run_weaken {Out : Type} (O : Flag → Tampering Sg → Answer Sg M × Flag)
    (γ : Word Sg) {q lam : ℕ} (a : LeakAlgorithm Sg M Out q lam) (q' lam' : ℕ) (h : q ≤ q')
    (h' : lam ≤ lam') (s : Flag) : (a.weaken q' lam' h h').run O γ s = a.run O γ s := by
  induction a generalizing q' lam' s with
  | output o => simp [weaken, run]
  | tamper f next ih =>
    cases q' with
    | zero => omega
    | succ q' => simp only [weaken, run]; exact ih _ _ _ _ _ _
  | leak i l g next ih =>
    rw [weaken, run_cast]
    simp only [run]
    exact ih _ _ _ _ _ _

/-- Leakage security for larger `q'`, `λ'` and a smaller error implies leakage security. -/
theorem Code.IsLeakageSecure.mono {C : Code Sg M} {kind : Kind} {q q' lam lam' : ℕ} {ε ε' : ℝ}
    (h : C.IsLeakageSecure kind q' lam' ε') (hq : q ≤ q') (hl : lam ≤ lam') (hε : ε' ≤ ε) :
    C.IsLeakageSecure kind q lam ε := by
  intro μ₀ μ₁ hne A
  have h1 := h μ₀ μ₁ hne fun m m' => (A m m').map fun a => a.weaken q' lam' hq hl
  unfold Code.leakAdvantage at h1 ⊢
  simp only [LeakTamper_eq, PMF.bind_map, Function.comp_def, LeakAlgorithm.run_weaken] at h1 ⊢
  exact h1.trans hε

/-- An algorithm without leakage queries. -/
def Algorithm.toLeak {Out : Type} : {q : ℕ} →
    Algorithm (Tampering Sg) (Answer Sg M) Out q → LeakAlgorithm Sg M Out q 0
  | _, .output o => .output o
  | _, .query f next => .tamper f fun a => (next a).toLeak

lemma Algorithm.run_toLeak {Out : Type} (O : Flag → Tampering Sg → Answer Sg M × Flag)
    (γ : Word Sg) {q : ℕ} (a : Algorithm (Tampering Sg) (Answer Sg M) Out q) (s : Flag) :
    a.toLeak.run O γ s = a.run O s := by
  induction a generalizing s with
  | output o => rfl
  | query f next ih => exact ih _ _

/-- Leakage security implies security in the sense of Definition 2.3. -/
theorem Code.IsLeakageSecure.isSecure {C : Code Sg M} {kind : Kind} {q lam : ℕ} {ε : ℝ}
    (h : C.IsLeakageSecure kind q lam ε) : C.IsSecure kind q ε := by
  intro μ₀ μ₁ hne A
  have h1 := h.mono le_rfl (Nat.zero_le lam) le_rfl μ₀ μ₁ hne fun m m' => (A m m').map (·.toLeak)
  unfold Code.leakAdvantage at h1
  unfold Code.advantage
  simp only [LeakTamper_eq, Tamper_eq, PMF.bind_map, Function.comp_def, Algorithm.run_toLeak] at h1 ⊢
  exact h1

end

end Paper
