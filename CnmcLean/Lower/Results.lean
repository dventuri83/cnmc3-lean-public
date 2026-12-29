/-
# Consequences of the attack (Appendix B.2): Theorem B.2, Corollaries B.3, B.4(ii) and
# B.7, Propositions B.5 and B.6
-/
import CnmcLean.Lower.Attack

open Finset Classical

namespace Paper

noncomputable section

variable {t : ℕ} {Sg : Fin t → Type} {M : Type}

/-! ### Auxiliary facts on distributions -/

lemma map_eq_pure {α β : Type} (P : PMF α) (F : α → β) (b : β) (h : ∀ a ∈ P.support, F a = b) :
    P.map F = PMF.pure b := by
  have h1 : P.bind (fun a => PMF.pure (F a)) = P.bind fun _ => PMF.pure b := by
    ext x
    simp only [PMF.bind_apply]
    refine tsum_congr fun a => ?_
    by_cases ha : a ∈ P.support
    · rw [h a ha]
    · rw [(PMF.apply_eq_zero_iff P a).2 ha, zero_mul, zero_mul]
  rw [PMF.bind_const] at h1
  exact h1

/-- Two distributions on bits, the second of which gives `0`: the distance is at least the
probability of `1` for the first. -/
lemma le_SD_pure_false (P : PMF Bool) :
    (P.toOuterMeasure {true}).toReal ≤ SD P (PMF.pure false) := by
  have := event_le_add_SD P (PMF.pure false) {true}
  simpa using this

/-! ### Theorem B.2 -/

variable [∀ j, Fintype (Sg j)]

/-- Theorem B.2 (`t`-state attack). Let `𝒜' = C.ambFor kind`, i.e. `𝒜' = 𝒜` for the super-strong
oracle and `𝒜' = 𝒜^msg` for the strong and for the weak one. For every `j ∈ 𝒜'` fix a witness
`w j`, with two different messages for the strong and for the weak oracle. Let `μ₀ ≠ μ₁`. For the
weak oracle assume moreover that `{μ₀, μ₁} ≠ 𝒲_j` for every `j ∈ 𝒜'`. If `|𝒜'| ≥ t - 2`, then there
is an adversary that makes at most `1 + ∑_{j ∈ 𝒜'} n_j` queries and has advantage `1` for the pair
`μ₀, μ₁`, and the oracle never self-destructs before its last query. (The adversary is
deterministic, and `n_j = nbits Sg j = ⌈log |Σ_j|⌉`.) -/
theorem attack_theorem (C : Code Sg M) (kind : Kind) {μ₀ μ₁ : M} (hne : μ₀ ≠ μ₁)
    (w : Fin t → Word Sg × Word Sg)
    (hw : ∀ j ∈ C.ambFor kind, C.IsWitness j (w j).1 (w j).2)
    (hmsg : kind ≠ .superStrong → ∀ j ∈ C.ambFor kind, C.Dec (w j).1 ≠ C.Dec (w j).2)
    (hweak : kind = .weak → ∀ j ∈ C.ambFor kind,
      ({some μ₀, some μ₁} : Set (Option M)) ≠ {C.Dec (w j).1, C.Dec (w j).2})
    (hA : t ≤ (C.ambFor kind).card + 2) :
    ∃ a : Algorithm (Tampering Sg) (Answer Sg M) Bool (1 + ∑ j ∈ C.ambFor kind, nbits Sg j),
      C.advantage kind (fun _ _ => PMF.pure a) μ₀ μ₁ = 1 ∧
        ∀ γ, C.Dec γ = some μ₀ ∨ C.Dec γ = some μ₁ →
          a.AliveBeforeLast (oracle kind C.Dec μ₀ μ₁ γ) .alive := by
  obtain ⟨a, ha⟩ := attack_deterministic C kind hne w hw hmsg hweak hA
  refine ⟨a, ?_, fun γ => (ha γ).2.2⟩
  rw [C.advantage_eq]
  refine le_antisymm (SD_le_one _ _) ?_
  simp only [Tamper_eq, PMF.pure_bind, Bool.false_eq_true, ite_false, ite_true]
  rw [map_eq_pure _ _ true fun γ hγ => (ha γ).1 (C.dec_of_mem_support hγ),
    map_eq_pure _ _ false fun γ hγ => (ha γ).2.1 (C.dec_of_mem_support hγ)]
  simpa using le_SD_pure_false (PMF.pure true)

/-- Theorem B.2 for the super-strong and for the strong oracle, where there is no condition on the
pair `μ₀, μ₁`, with the total number of queries `1 + ∑_j n_j`. -/
lemma exists_attack (C : Code Sg M) {kind : Kind} (hk : kind ≠ .weak)
    (hA : t ≤ (C.ambFor kind).card + 2) {μ₀ μ₁ : M} (hne : μ₀ ≠ μ₁) :
    ∃ a : Algorithm (Tampering Sg) (Answer Sg M) Bool (1 + ∑ j, nbits Sg j),
      ∀ γ, (C.Dec γ = some μ₀ → a.run (oracle kind C.Dec μ₀ μ₁ γ) .alive = true) ∧
        (C.Dec γ = some μ₁ → a.run (oracle kind C.Dec μ₀ μ₁ γ) .alive = false) := by
  have h : ∀ j, ∃ w : Word Sg × Word Sg, j ∈ C.ambFor kind → C.IsWitness j w.1 w.2 ∧
      (kind ≠ .superStrong → C.Dec w.1 ≠ C.Dec w.2) := by
    intro j
    by_cases hj : j ∈ C.ambFor kind
    · obtain ⟨γ₀, γ₁, h1⟩ := C.exists_witness hj
      exact ⟨(γ₀, γ₁), fun _ => h1⟩
    · obtain ⟨γ, -⟩ := (C.Enc μ₀).support_nonempty
      exact ⟨(γ, γ), fun h => absurd h hj⟩
  choose w hw using h
  obtain ⟨a, ha⟩ := attack_deterministic C kind hne w (fun j hj => (hw j hj).1)
    (fun hk j hj => (hw j hj).2 hk) (fun h => absurd h hk) hA
  refine ⟨a.weaken _ (Nat.add_le_add_left (Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _) 1),
    fun γ => ?_⟩
  rw [Algorithm.run_weaken]
  exact ⟨(ha γ).1, (ha γ).2.1⟩

/-- An algorithm that recognises the message has advantage `1`. -/
lemma advantage_one (C : Code Sg M) {kind : Kind} {μ₀ μ₁ : M} {q : ℕ}
    {a : Algorithm (Tampering Sg) (Answer Sg M) Bool q}
    (ha : ∀ γ, (C.Dec γ = some μ₀ → a.run (oracle kind C.Dec μ₀ μ₁ γ) .alive = true) ∧
        (C.Dec γ = some μ₁ → a.run (oracle kind C.Dec μ₀ μ₁ γ) .alive = false)) :
    C.advantage kind (fun _ _ => PMF.pure a) μ₀ μ₁ = 1 := by
  rw [C.advantage_eq]
  refine le_antisymm (SD_le_one _ _) ?_
  simp only [Tamper_eq, PMF.pure_bind, Bool.false_eq_true, ite_false, ite_true]
  rw [map_eq_pure _ _ true fun γ hγ => (ha γ).1 (C.dec_of_mem_support hγ),
    map_eq_pure _ _ false fun γ hγ => (ha γ).2 (C.dec_of_mem_support hγ)]
  simpa using le_SD_pure_false (PMF.pure true)

/-! ### Corollary B.3 -/

/-- Corollary B.3: a code that is `(1 + ∑_j n_j, ε)`-secure with `ε < 1` against the super-strong
(resp. the strong) oracle satisfies `|𝒜| ≤ t - 3` (resp. `|𝒜^msg| ≤ t - 3`). -/
theorem count [Nontrivial M] (C : Code Sg M) {kind : Kind} (hk : kind ≠ .weak) {ε : ℝ}
    (hε : ε < 1) (hsec : C.IsSecure kind (1 + ∑ j, nbits Sg j) ε) :
    (C.ambFor kind).card + 3 ≤ t := by
  by_contra hA
  obtain ⟨μ₀, μ₁, hne⟩ := exists_pair_ne M
  obtain ⟨a, ha⟩ := exists_attack C hk (by omega) hne
  have h1 := hsec μ₀ μ₁ hne fun _ _ => PMF.pure a
  rw [advantage_one C ha] at h1
  linarith

/-- Corollary B.3(i): for `t ≤ 2` no such code exists, for either oracle. -/
theorem count_two [Nontrivial M] (ht : t ≤ 2) (C : Code Sg M) {kind : Kind} (hk : kind ≠ .weak)
    {ε : ℝ} (hε : ε < 1) : ¬ C.IsSecure kind (1 + ∑ j, nbits Sg j) ε := fun h => by
  have := count C hk hε h
  omega

omit [∀ j, Fintype (Sg j)] in
/-- For three states and `𝒜' = ∅`, two valid codewords that agree in two coordinates are equal
(for the super-strong oracle), or have the same message (for the strong and for the weak one). -/
lemma eq_of_two {Sg : Fin 3 → Type} (C : Code Sg M) {kind : Kind} (h0 : C.ambFor kind = ∅)
    {i j : Fin 3} (hij : i ≠ j) {γ γ' : Word Sg} (h : C.Valid γ) (h' : C.Valid γ')
    (hi : γ i = γ' i) (hj : γ j = γ' j) :
    (kind = .superStrong → γ = γ') ∧ C.Dec γ = C.Dec γ' := by
  obtain ⟨l, hl⟩ : ∃ l : Fin 3, ∀ x, x ≠ l → x = i ∨ x = j := by
    clear hi hj
    revert i j; decide
  have hline : ∀ x, x ≠ l → γ x = γ' x := by
    intro x hx
    rcases hl x hx with rfl | rfl
    · exact hi
    · exact hj
  have hno : ∀ hne : γ ≠ γ', ¬ (kind ≠ .superStrong → C.Dec γ ≠ C.Dec γ') := fun hne hD => by
    have := Code.IsWitness.mem_ambFor (kind := kind) ⟨h, h', hne, hline⟩ hD
    rw [h0] at this
    exact absurd this (Finset.notMem_empty _)
  constructor
  · intro hk
    by_contra hne
    exact hno hne fun h => absurd hk h
  · by_contra hne
    exact hno (fun e => hne (by rw [e])) fun _ => hne

/-- Corollary B.3(ii): for `t = 3` and the super-strong oracle, any two states of a valid codeword
determine the third, i.e. `Γ` is a partial Latin square. Hence `|Γ| ≤ |Σ_i| |Σ_j|` for `i ≠ j`. -/
theorem count_latin {Sg : Fin 3 → Type} [∀ j, Fintype (Sg j)] [Nontrivial M] (C : Code Sg M)
    {ε : ℝ} (hε : ε < 1) (hsec : C.IsSecure .superStrong (1 + ∑ j, nbits Sg j) ε) :
    (∀ i j : Fin 3, i ≠ j → ∀ γ γ', C.Valid γ → C.Valid γ' → γ i = γ' i → γ j = γ' j → γ = γ') ∧
      ∀ i j : Fin 3, i ≠ j →
        (univ.filter fun γ => C.Valid γ).card ≤ Fintype.card (Sg i) * Fintype.card (Sg j) := by
  have h0 : C.ambFor .superStrong = ∅ :=
    card_eq_zero.1 (by have := count C (by simp) hε hsec; omega)
  have hinj : ∀ i j : Fin 3, i ≠ j → ∀ γ γ', C.Valid γ → C.Valid γ' → γ i = γ' i → γ j = γ' j →
      γ = γ' := fun i j hij γ γ' h h' hi hj => (eq_of_two C h0 hij h h' hi hj).1 rfl
  refine ⟨hinj, fun i j hij => ?_⟩
  calc (univ.filter fun γ => C.Valid γ).card
      = ((univ.filter fun γ => C.Valid γ).image fun γ => (γ i, γ j)).card := by
        refine (card_image_of_injOn fun γ hγ γ' hγ' h => ?_).symm
        have h1 := (mem_filter.1 (mem_coe.1 hγ)).2
        have h2 := (mem_filter.1 (mem_coe.1 hγ')).2
        exact hinj i j hij γ γ' h1 h2 (Prod.mk.inj h).1 (Prod.mk.inj h).2
    _ ≤ Fintype.card (Sg i × Sg j) := card_le_univ _
    _ = _ := Fintype.card_prod _ _

/-- Corollary B.3(iii): for `t = 3` and the strong oracle, any two states of a valid codeword
determine its message. -/
theorem count_message {Sg : Fin 3 → Type} [∀ j, Fintype (Sg j)] [Nontrivial M] (C : Code Sg M)
    {ε : ℝ} (hε : ε < 1) (hsec : C.IsSecure .strong (1 + ∑ j, nbits Sg j) ε) :
    ∀ i j : Fin 3, i ≠ j → ∀ γ γ', C.Valid γ → C.Valid γ' → γ i = γ' i → γ j = γ' j →
      C.Dec γ = C.Dec γ' := by
  have h0 : C.ambFor .strong = ∅ :=
    card_eq_zero.1 (by have := count C (by simp) hε hsec; omega)
  exact fun i j hij γ γ' h h' hi hj => (eq_of_two C h0 hij h h' hi hj).2

/-! ### Corollary B.4(ii) -/

/-- Corollary B.4(ii): for `t ≤ 2`, for every `t`-split-state code and for every pair `μ₀ ≠ μ₁`,
there is an adversary that makes at most `1 + ∑_j n_j` queries to the super-strong (or to the
strong) oracle and has advantage `1` for this pair. -/
theorem two_states_attack (ht : t ≤ 2) (C : Code Sg M) {kind : Kind} (hk : kind ≠ .weak)
    {μ₀ μ₁ : M} (hne : μ₀ ≠ μ₁) :
    ∃ A : Adversary Sg M (1 + ∑ j, nbits Sg j),
      C.advantage kind A μ₀ μ₁ = 1 := by
  obtain ⟨a, ha⟩ := exists_attack C hk (by omega) hne
  exact ⟨_, advantage_one C ha⟩

omit [∀ j, Fintype (Sg j)] in
/-- If the states have `n` bits, then `1 + ∑_j n_j = t n + 1`. -/
lemma sum_nbits_bits (t n : ℕ) : 1 + ∑ j, nbits (fun _ : Fin t => Bits n) j = t * n + 1 := by
  have : ∀ j : Fin t, nbits (fun _ : Fin t => Bits n) j = n := by
    intro j
    simp [nbits, Nat.clog_pow]
  simp [this, add_comm]

/-! ### Proposition B.5 -/

/-- Proposition B.5: let `t ≤ 2`, and consider a `(1-ν)`-correct `t`-split-state code in the CRS
model. For every pair `μ₀ ≠ μ₁` there is an adversary that makes at most `1 + ∑_j n_j` queries to
the super-strong (or to the strong) oracle, and has advantage at least `1 - ν` for this pair. -/
theorem two_states_crs {Crs : Type} (ht : t ≤ 2) (C : CRSCode Crs Sg M) {ν : ℝ}
    (hC : C.IsCorrect ν) {kind : Kind} (hk : kind ≠ .weak) {μ₀ μ₁ : M} (hne : μ₀ ≠ μ₁) :
    ∃ A : Crs → Adversary Sg M (1 + ∑ j, nbits Sg j),
      1 - ν ≤ C.advantage kind A μ₀ μ₁ := by
  -- the good strings
  set good : Crs → Prop := fun crs =>
    ∀ μ, (do let γ ← C.Enc crs μ; return C.Dec crs γ) = PMF.pure (some μ) with hgood
  -- for a good string run the adversary of Theorem B.2, otherwise output `0` without any query
  have h : ∀ crs, ∃ a : Algorithm (Tampering Sg) (Answer Sg M) Bool (1 + ∑ j, nbits Sg j),
      (C.Enc crs μ₀).map (fun γ => a.run (oracle kind (C.Dec crs) μ₀ μ₁ γ) .alive) =
          PMF.pure (decide (good crs)) ∧
        (C.Enc crs μ₁).map (fun γ => a.run (oracle kind (C.Dec crs) μ₀ μ₁ γ) .alive) =
          PMF.pure false := by
    intro crs
    by_cases hg : good crs
    · set C' : Code Sg M := ⟨C.Enc crs, C.Dec crs, hg⟩
      obtain ⟨a, ha⟩ := exists_attack C' hk (by omega) hne
      refine ⟨a, ?_, ?_⟩
      · rw [decide_eq_true hg]
        exact map_eq_pure _ _ true fun γ hγ => (ha γ).1 (C'.dec_of_mem_support hγ)
      · exact map_eq_pure _ _ false fun γ hγ => (ha γ).2 (C'.dec_of_mem_support hγ)
    · refine ⟨.output false, ?_, ?_⟩
      · rw [decide_eq_false hg]
        exact map_eq_pure _ _ false fun _ _ => rfl
      · exact map_eq_pure _ _ false fun _ _ => rfl
  choose a ha using h
  refine ⟨fun crs _ _ => PMF.pure (a crs), ?_⟩
  have hT : ∀ b, C.Tamper kind (fun crs _ _ => PMF.pure (a crs)) μ₀ μ₁ b = C.Gen.bind fun crs =>
      (C.Enc crs (if b then μ₁ else μ₀)).map
        fun γ => (a crs).run (oracle kind (C.Dec crs) μ₀ μ₁ γ) .alive := by
    intro b
    change C.Gen.bind (fun crs => (C.Enc crs _).bind fun γ => (PMF.pure (a crs)).bind _) = _
    simp only [PMF.pure_bind]
    rfl
  have h0 : C.Tamper kind (fun crs _ _ => PMF.pure (a crs)) μ₀ μ₁ false =
      C.Gen.map fun crs => decide (good crs) := by
    rw [hT]
    exact congrArg _ (funext fun crs => (ha crs).1)
  have h1 : C.Tamper kind (fun crs _ _ => PMF.pure (a crs)) μ₀ μ₁ true = PMF.pure false := by
    rw [hT]
    refine (congrArg _ (funext fun crs => (ha crs).2)).trans (PMF.bind_const _ _)
  rw [C.advantage_eq, h0, h1]
  refine le_trans ?_ (le_SD_pure_false _)
  rw [PMF.toOuterMeasure_map_apply]
  have : (fun crs => decide (good crs)) ⁻¹' {true} = {crs | good crs} := by
    ext crs; simp
  rw [this]
  exact hC

/-! ### Proposition B.6 -/

omit [∀ j, Fintype (Sg j)] in
/-- Proposition B.6: if there are two messages and every point is a valid codeword, then the code is
`(q, 0)`-secure against the weak oracle for every `q`. -/
theorem two_messages (hM : Nat.card M = 2) (C : Code Sg M) (hΓ : ∀ γ, C.Valid γ) (q : ℕ) :
    C.IsSecure .weak q 0 := by
  intro μ₀ μ₁ hne A
  have hall : ∀ μ : M, μ = μ₀ ∨ μ = μ₁ := by
    obtain ⟨x, y, -, hu⟩ := Nat.card_eq_two_iff.1 hM
    intro μ
    have h1 : μ ∈ ({x, y} : Set M) := hu ▸ Set.mem_univ _
    have h2 : μ₀ ∈ ({x, y} : Set M) := hu ▸ Set.mem_univ _
    have h3 : μ₁ ∈ ({x, y} : Set M) := hu ▸ Set.mem_univ _
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1 h2 h3
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> rcases h3 with rfl | rfl <;>
      first | exact absurd rfl hne | simp
  -- every answer is `same`
  have hO : ∀ γ f, oracle .weak C.Dec μ₀ μ₁ γ .alive f = (.same, .alive) := by
    intro γ f
    obtain ⟨μ, hμ⟩ := hΓ (f.apply γ)
    simp only [oracle, hμ, lastStep, hall μ, ite_true, ite_self]
  -- the output does not depend on the codeword
  have hrun : ∀ {q : ℕ} (a : Algorithm (Tampering Sg) (Answer Sg M) Bool q) (γ : Word Sg),
      a.run (oracle .weak C.Dec μ₀ μ₁ γ) .alive = a.run (fun _ _ => (.same, .alive)) .alive := by
    intro q a γ
    induction a with
    | output o => rfl
    | query f next ih => simp only [Algorithm.run, hO]; exact ih _
  have hT : ∀ b, Tamper .weak C A μ₀ μ₁ b =
      (A μ₀ μ₁).bind fun a => PMF.pure (a.run (fun _ _ => (.same, .alive)) .alive) := by
    intro b
    rw [Tamper_eq]
    exact congrArg _ (funext fun a => map_eq_pure _ _ _ fun γ _ => hrun a γ)
  rw [C.advantage_eq, hT, hT, SD_self]

/-- The inner product `⟨x, y⟩` modulo `2`. -/
def innerProduct {n : ℕ} (x y : Bits n) : Bool :=
  decide ((univ.filter fun i => x i && y i).card % 2 = 1)

/-- `innerProduct` takes both values. -/
lemma innerProduct_surj {n : ℕ} (hn : 1 ≤ n) (μ : Bool) :
    (univ.filter fun γ : Word (fun _ : Fin 2 => Bits n) =>
      innerProduct (γ 0) (γ 1) = μ).Nonempty := by
  cases μ
  · refine ⟨fun _ _ => false, ?_⟩
    simp [innerProduct]
  · refine ⟨fun _ i => decide (i = ⟨0, hn⟩), ?_⟩
    have : (univ.filter fun i : Fin n => i = ⟨0, hn⟩) = {⟨0, hn⟩} := by ext i; simp
    simp [innerProduct, this]

/-- The example of Proposition B.6: `t = 2`, `Σ₁ = Σ₂ = {0,1}^n`, `Dec(x, y) = ⟨x, y⟩`, and
`Enc(μ)` is uniform on `Dec⁻¹(μ)`. -/
def innerProductCode (n : ℕ) (hn : 1 ≤ n) : Code (fun _ : Fin 2 => Bits n) Bool where
  Enc μ := unif _ (innerProduct_surj hn μ)
  Dec γ := some (innerProduct (γ 0) (γ 1))
  correct μ := map_eq_pure _ _ _ fun γ hγ => by
    rw [PMF.mem_support_iff, unif_apply] at hγ
    split_ifs at hγ with h
    · rw [(mem_filter.1 h).2]
    · exact absurd rfl hγ

/-- Proposition B.6, the example. -/
theorem innerProductCode_weak (n : ℕ) (hn : 1 ≤ n) (q : ℕ) :
    (innerProductCode n hn).IsSecure .weak q 0 :=
  two_messages (by simp) _ (fun _ => ⟨_, rfl⟩) q

/-! ### Corollary B.7 -/

/-- Proof of Corollary B.7: if `|𝒜^msg| ≥ t - 2` and there are more than `t` pairs of messages, then
some pair differs from all the sets `𝒲_j`, and Theorem B.2 gives an adversary against the weak
oracle with advantage `1` for this pair. -/
theorem weak_attack [Fintype M] (hM : t < (Fintype.card M).choose 2) (C : Code Sg M)
    (hA : t ≤ C.ambMsg.card + 2) :
    ∃ μ₀ μ₁ : M, μ₀ ≠ μ₁ ∧ ∃ A : Adversary Sg M (1 + ∑ j, nbits Sg j),
      C.advantage .weak A μ₀ μ₁ = 1 := by
  have hpos : 1 < Fintype.card M := by
    by_contra h
    rw [Nat.choose_eq_zero_of_lt (by omega)] at hM
    omega
  obtain ⟨m, -⟩ := Fintype.exists_pair_of_one_lt_card hpos
  have h : ∀ j, ∃ w : Word Sg × Word Sg, j ∈ C.ambMsg → C.IsWitness j w.1 w.2 ∧
      C.Dec w.1 ≠ C.Dec w.2 := by
    intro j
    by_cases hj : j ∈ C.ambMsg
    · obtain ⟨γ₀, γ₁, h1, h2⟩ := C.exists_witness (kind := .weak) hj
      exact ⟨(γ₀, γ₁), fun _ => ⟨h1, h2 (by simp)⟩⟩
    · obtain ⟨γ, -⟩ := (C.Enc m).support_nonempty
      exact ⟨(γ, γ), fun h => absurd h hj⟩
  choose w hw using h
  -- a pair that differs from all the sets `𝒲_j`
  obtain ⟨P, hP, hPW⟩ : ∃ P ∈ powersetCard 2 (univ : Finset M),
      P ∉ univ.image fun j : Fin t => ({(C.Dec (w j).1).getD m, (C.Dec (w j).2).getD m} : Finset M) := by
    refine exists_mem_notMem_of_card_lt_card ?_
    rw [card_powersetCard, card_univ]
    exact card_image_le.trans_lt (by simpa using hM)
  obtain ⟨μ₀, μ₁, hne, rfl⟩ := card_eq_two.1 (mem_powersetCard.1 hP).2
  refine ⟨μ₀, μ₁, hne, ?_⟩
  have hW : ∀ j ∈ C.ambMsg,
      ({some μ₀, some μ₁} : Set (Option M)) ≠ {C.Dec (w j).1, C.Dec (w j).2} := by
    intro j hj hW
    refine hPW (mem_image.2 ⟨j, mem_univ _, ?_⟩)
    obtain ⟨⟨m₀, hm₀⟩, ⟨m₁, hm₁⟩, -⟩ := (hw j hj).1
    rw [hm₀, hm₁] at hW ⊢
    ext x
    have := Set.ext_iff.1 hW (some x)
    simpa [eq_comm] using this.symm
  obtain ⟨a, ha⟩ := attack_deterministic C .weak hne w (fun j hj => (hw j hj).1)
    (fun _ j hj => (hw j hj).2) (fun _ => hW) hA
  refine ⟨fun _ _ => PMF.pure (a.weaken _ (Nat.add_le_add_left
    (Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _) 1)), advantage_one C fun γ => ?_⟩
  rw [Algorithm.run_weaken]
  exact ⟨(ha γ).1, (ha γ).2.1⟩

/-- Corollary B.7: let `binom(|M|, 2) > t`. A code that is `(1 + ∑_j n_j, ε)`-secure against the weak
oracle with `ε < 1` satisfies `|𝒜^msg| ≤ t - 3`. -/
theorem count_weak [Fintype M] (hM : t < (Fintype.card M).choose 2) (C : Code Sg M) {ε : ℝ}
    (hε : ε < 1) (hsec : C.IsSecure .weak (1 + ∑ j, nbits Sg j) ε) : C.ambMsg.card + 3 ≤ t := by
  by_contra hA
  obtain ⟨μ₀, μ₁, hne, A, h⟩ := weak_attack hM C (by omega)
  have h1 := hsec μ₀ μ₁ hne A
  rw [h] at h1
  linarith

lemma three_le_choose {k : ℕ} (hk : 3 ≤ k) : 3 ≤ k.choose 2 :=
  (by decide : 3 ≤ Nat.choose 3 2).trans (Nat.choose_le_choose 2 hk)

/-- Corollary B.7(i): for every code with at most two states and at least three messages, there is
an adversary with at most `1 + ∑_j n_j` queries to the weak oracle and advantage `1` for some pair
`μ₀ ≠ μ₁`. -/
theorem weak_two_states [Fintype M] (ht : t ≤ 2) (hM : 3 ≤ Fintype.card M) (C : Code Sg M) :
    ∃ μ₀ μ₁ : M, μ₀ ≠ μ₁ ∧ ∃ A : Adversary Sg M (1 + ∑ j, nbits Sg j),
      C.advantage .weak A μ₀ μ₁ = 1 :=
  weak_attack (by have := three_le_choose hM; omega) C (by omega)

/-- Corollary B.7(ii): for `t = 3` and `|M| ≥ 4`, any two states of a valid codeword determine its
message. -/
theorem weak_three_states {Sg : Fin 3 → Type} [∀ j, Fintype (Sg j)] [Fintype M]
    (hM : 4 ≤ Fintype.card M) (C : Code Sg M) {ε : ℝ} (hε : ε < 1)
    (hsec : C.IsSecure .weak (1 + ∑ j, nbits Sg j) ε) :
    ∀ i j : Fin 3, i ≠ j → ∀ γ γ', C.Valid γ → C.Valid γ' → γ i = γ' i → γ j = γ' j →
      C.Dec γ = C.Dec γ' := by
  have h6 : 6 ≤ (Fintype.card M).choose 2 :=
    (by decide : 6 ≤ Nat.choose 4 2).trans (Nat.choose_le_choose 2 hM)
  have h0 : C.ambFor .weak = ∅ :=
    card_eq_zero.1 (by have := count_weak (by omega) C hε hsec; exact (by omega : C.ambMsg.card = 0))
  exact fun i j hij γ γ' h h' hi hj => (eq_of_two C h0 hij h h' hi hj).2

end

end Paper
