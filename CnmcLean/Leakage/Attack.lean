/-
# Leakage: an upper bound for codes with three states (Proposition A.6)

If a code with three states is secure without leakage, then any two states of a valid codeword
determine its message (Corollary B.3(iii)). Hence leakage of one whole state and of one more bit
breaks it: the adversary asks for the state `i`, and then it asks the state `j` whether the two states
belong to a codeword of `μ₀`.
-/
import CnmcLean.Leakage.Def
import CnmcLean.Lower.Results

open Classical

namespace Paper

noncomputable section

variable {Sg : Fin 3 → Type} [∀ j, Fintype (Sg j)] {M : Type}

/-- The injective encoding of the state `i` with `n_i` bits. -/
def stateBits (i : Fin 3) (x : Sg i) : Bits (nbits Sg i) := fun k => bit i x k

lemma stateBits_injective (i : Fin 3) : Function.Injective (stateBits (Sg := Sg) i) := by
  intro x y h
  exact bit_inj i fun k hk => congrFun h ⟨k, hk⟩

/-- The adversary. It leaks the state `i` (`n_i` bits) and then, from the state `j`, the bit that is `1`
if and only if some `γ'` with `Dec(γ') = μ₀` has the same states `i` and `j`. It outputs this bit. -/
def leakAttack (C : Code Sg M) (i j : Fin 3) (μ₀ : M) :
    LeakAlgorithm Sg M Bool 0 (nbits Sg i + 1) :=
  .leak (lam := 1 + 0) i (nbits Sg i) (stateBits i) fun y =>
    .leak j 1 (fun b _ => decide (∃ γ', C.Dec γ' = some μ₀ ∧ some (stateBits i (γ' i)) = y ∧ γ' j = b))
      fun z => .output (decide (z = some fun _ => true))

lemma leakAttack_run (C : Code Sg M) (i j : Fin 3) (μ₀ : M)
    (O : Flag → Tampering Sg → Answer Sg M × Flag) (γ : Word Sg) :
    (leakAttack C i j μ₀).run O γ .alive =
      decide (∃ γ', C.Dec γ' = some μ₀ ∧ γ' i = γ i ∧ γ' j = γ j) := by
  simp only [leakAttack, LeakAlgorithm.run, leakOracle, Option.some.injEq,
    (stateBits_injective i).eq_iff]
  rw [decide_eq_decide]
  constructor
  · intro h; simpa using congrFun h 0
  · intro h; funext k; simpa using h

/-- If two states of a valid codeword determine its message, then `n_i + 1` bits of leakage and no
tampering query give advantage `1`. -/
theorem leakAttack_advantage [Nontrivial M] (C : Code Sg M) {ε : ℝ} (hε : ε < 1)
    (hsec : C.IsSecure .strong (1 + ∑ j, nbits Sg j) ε) (kind : Kind) {μ₀ μ₁ : M} (hne : μ₀ ≠ μ₁)
    {i j : Fin 3} (hij : i ≠ j) :
    C.leakAdvantage kind (fun _ _ => PMF.pure (leakAttack C i j μ₀)) μ₀ μ₁ = 1 := by
  have h0 : ∀ γ, C.Dec γ = some μ₀ →
      (leakAttack C i j μ₀).run (oracle kind C.Dec μ₀ μ₁ γ) γ .alive = true := by
    intro γ h
    rw [leakAttack_run, decide_eq_true_eq]
    exact ⟨γ, h, rfl, rfl⟩
  have h1 : ∀ γ, C.Dec γ = some μ₁ →
      (leakAttack C i j μ₀).run (oracle kind C.Dec μ₀ μ₁ γ) γ .alive = false := by
    intro γ h
    rw [leakAttack_run, decide_eq_false_iff_not]
    rintro ⟨γ', h', hi, hj⟩
    have := count_message C hε hsec i j hij γ' γ ⟨_, h'⟩ ⟨_, h⟩ hi hj
    rw [h', h] at this
    exact hne (Option.some.inj this)
  have hT : ∀ b, LeakTamper kind C (fun _ _ => PMF.pure (leakAttack C i j μ₀)) μ₀ μ₁ b =
      (C.Enc (if b then μ₁ else μ₀)).map
        fun γ => (leakAttack C i j μ₀).run (oracle kind C.Dec μ₀ μ₁ γ) γ .alive := by
    intro b
    unfold LeakTamper
    change (C.Enc _).bind (fun γ => (PMF.pure _).bind fun a => PMF.pure _) = _
    simp only [PMF.pure_bind]
    rfl
  unfold Code.leakAdvantage
  simp only [hT, Bool.false_eq_true, ite_false, ite_true]
  rw [map_eq_pure _ _ true fun γ hγ => h0 γ (C.dec_of_mem_support hγ),
    map_eq_pure _ _ false fun γ hγ => h1 γ (C.dec_of_mem_support hγ)]
  norm_num [PMF.pure_apply]

end

end Paper
