/-
# The attack for `t` states and for the three oracles (Appendix B.2, Theorem B.2)
-/
import CnmcLean.Oracles

open Finset Classical

namespace Paper

noncomputable section

variable {t : ℕ} {Sg : Fin t → Type} {M : Type}

/-! ### Codes -/

/-- Every codeword that `Enc(μ)` can output decodes to `μ`. -/
lemma Code.dec_of_mem_support (C : Code Sg M) {μ : M} {γ : Word Sg} (h : γ ∈ (C.Enc μ).support) :
    C.Dec γ = some μ := by
  have h1 : (C.Enc μ).map C.Dec = PMF.pure (some μ) := C.correct μ
  have h2 : C.Dec γ ∈ ((C.Enc μ).map C.Dec).support := by
    rw [PMF.support_map]; exact ⟨γ, h, rfl⟩
  rw [h1, PMF.support_pure] at h2
  exact h2

/-- `γ` is a valid codeword, i.e. `γ ∈ Γ = Dec⁻¹(M)`. -/
def Code.Valid (C : Code Sg M) (γ : Word Sg) : Prop := ∃ μ, C.Dec γ = some μ

/-! ### Definition B.1 -/

/-- Definition B.1: `(γ⁰, γ¹)` is a witness that coordinate `j` is ambiguous. -/
def Code.IsWitness (C : Code Sg M) (j : Fin t) (γ₀ γ₁ : Word Sg) : Prop :=
  C.Valid γ₀ ∧ C.Valid γ₁ ∧ γ₀ ≠ γ₁ ∧ ∀ l, l ≠ j → γ₀ l = γ₁ l

/-- Definition B.1: the set `𝒜` of the ambiguous coordinates. -/
def Code.amb (C : Code Sg M) : Finset (Fin t) := univ.filter fun j => ∃ γ₀ γ₁, C.IsWitness j γ₀ γ₁

/-- Definition B.1: the set `𝒜^msg` of the message-ambiguous coordinates. -/
def Code.ambMsg (C : Code Sg M) : Finset (Fin t) :=
  univ.filter fun j => ∃ γ₀ γ₁, C.IsWitness j γ₀ γ₁ ∧ C.Dec γ₀ ≠ C.Dec γ₁

/-- The set `𝒜'` of Theorem B.2: `𝒜` for the super-strong oracle, and `𝒜^msg` for the strong and
for the weak one. -/
def Code.ambFor (C : Code Sg M) : Kind → Finset (Fin t)
  | .superStrong => C.amb
  | .strong => C.ambMsg
  | .weak => C.ambMsg

lemma Code.IsWitness.mem_ambFor {C : Code Sg M} {j : Fin t} {γ₀ γ₁ : Word Sg}
    (h : C.IsWitness j γ₀ γ₁) {kind : Kind} (hD : kind ≠ .superStrong → C.Dec γ₀ ≠ C.Dec γ₁) :
    j ∈ C.ambFor kind := by
  cases kind
  · exact mem_filter.2 ⟨mem_univ _, _, _, h⟩
  · exact mem_filter.2 ⟨mem_univ _, _, _, h, hD (by simp)⟩
  · exact mem_filter.2 ⟨mem_univ _, _, _, h, hD (by simp)⟩

lemma Code.exists_witness {C : Code Sg M} {kind : Kind} {j : Fin t} (h : j ∈ C.ambFor kind) :
    ∃ γ₀ γ₁, C.IsWitness j γ₀ γ₁ ∧ (kind ≠ .superStrong → C.Dec γ₀ ≠ C.Dec γ₁) := by
  cases kind
  · obtain ⟨γ₀, γ₁, h1⟩ := (mem_filter.1 h).2
    exact ⟨γ₀, γ₁, h1, fun h => absurd rfl h⟩
  · obtain ⟨γ₀, γ₁, h1, h2⟩ := (mem_filter.1 h).2
    exact ⟨γ₀, γ₁, h1, fun _ => h2⟩
  · obtain ⟨γ₀, γ₁, h1, h2⟩ := (mem_filter.1 h).2
    exact ⟨γ₀, γ₁, h1, fun _ => h2⟩

/-! ### The bits of a state -/

variable [∀ j, Fintype (Sg j)]

variable (Sg) in
/-- `n_j = ⌈log |Σ_j|⌉`, the number of bits that are necessary to write the `j`-th state. -/
def nbits (j : Fin t) : ℕ := Nat.clog 2 (Fintype.card (Sg j))

/-- The `i`-th bit of `b_j(y)`, for a fixed injection `b_j : Σ_j → {0,1}^{n_j}`. -/
def bit (j : Fin t) (y : Sg j) (i : ℕ) : Bool := ((Fintype.equivFin (Sg j) y : ℕ)).testBit i

lemma bit_inj (j : Fin t) {y y' : Sg j} (h : ∀ i < nbits Sg j, bit j y i = bit j y' i) :
    y = y' := by
  apply (Fintype.equivFin (Sg j)).injective
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < nbits Sg j
  · exact h i hi
  · have hle : Fintype.card (Sg j) ≤ 2 ^ i :=
      (Nat.le_pow_clog (by norm_num) _).trans (Nat.pow_le_pow_right (by norm_num) (by
        unfold nbits at hi; omega))
    rw [Nat.testBit_eq_false_of_lt ((Fintype.equivFin (Sg j) y).2.trans_le hle),
      Nat.testBit_eq_false_of_lt ((Fintype.equivFin (Sg j) y').2.trans_le hle)]

/-! ### The adversary -/

/-- The codeword `γ̃ᵇ` of a witness. -/
def pick (w : Word Sg × Word Sg) (b : Bool) : Word Sg := if b then w.2 else w.1

/-- The query of the learning phase: `f_j(y) = γ̃ᵇ_j`, where `b` is the `i`-th bit of `b_j(y)`, and
`f_l` is the constant `γ̃⁰_l = γ̃¹_l` for `l ≠ j`. -/
def bitQuery (w : Word Sg × Word Sg) (j : Fin t) (i : ℕ) : Tampering Sg :=
  fun l y => if l = j then pick w (bit l y i) l else w.1 l

lemma bitQuery_apply {C : Code Sg M} {w : Word Sg × Word Sg} {j : Fin t}
    (hw : C.IsWitness j w.1 w.2) (i : ℕ) (γ : Word Sg) :
    (bitQuery w j i).apply γ = pick w (bit j (γ j) i) := by
  funext l
  by_cases hl : l = j
  · subst hl; simp [Tampering.apply, bitQuery]
  · simp only [Tampering.apply, bitQuery, hl, ite_false, pick]
    split_ifs
    · exact hw.2.2.2 l hl
    · rfl

/-- The answer to a tampered codeword `γ' ≠ γ` that is valid. -/
def answerOn (C : Code Sg M) (kind : Kind) (μ₀ μ₁ : M) (γ' : Word Sg) : Answer Sg M :=
  lastStep μ₀ μ₁ γ' ((C.Dec γ').getD μ₀) kind

/-- `𝒱`: the points that agree with `γ*` in the coordinates in `𝒜'`. -/
def InV (A' : Finset (Fin t)) (γs γ : Word Sg) : Prop := ∀ j ∈ A', γ j = γs j

/-- `μ̂_r(y)`: the message of a valid codeword of `𝒱` whose `r`-th state is `y`; it is `none` if
`y ∉ 𝒴_r`, i.e. if there is no such codeword. -/
def muHat (C : Code Sg M) (A' : Finset (Fin t)) (γs : Word Sg) (r : Fin t) (y : Sg r) : Option M :=
  if h : ∃ γ, InV A' γs γ ∧ C.Valid γ ∧ γ r = y then C.Dec h.choose else none

/-- The query of the finishing phase: the identity on the coordinates in `𝒜'`, and on the other
ones the identity where `μ̂ = μ₀` and the constant `p` (a point of `𝒱 ∖ Γ`) elsewhere. -/
def finishQuery (C : Code Sg M) (A' : Finset (Fin t)) (μ₀ : M) (γs p : Word Sg) : Tampering Sg :=
  fun l y => if l ∈ A' then y else if muHat C A' γs l y = some μ₀ then y else p l

/-- The finishing phase, for `γ* = C_{𝒜'}`. If two coordinates are not in `𝒜'` and `𝒱 ⊄ Γ`, then
the adversary asks one query. Otherwise all the points of `𝒱 ∩ Γ` have the same message, and the
adversary computes it from `γ*`. -/
def finish (C : Code Sg M) (A' : Finset (Fin t)) (μ₀ : M) (γs : Word Sg) :
    Algorithm (Tampering Sg) (Answer Sg M) Bool 1 :=
  if h : (∃ r l, r < l ∧ r ∉ A' ∧ l ∉ A') ∧ ∃ p, InV A' γs p ∧ ¬ C.Valid p then
    .query (finishQuery C A' μ₀ γs h.2.choose) fun a => .output (decide (a = .same))
  else .output (decide (∃ γ, InV A' γs γ ∧ C.Dec γ = some μ₀))

/-- The point `γ* = C_{𝒜'}` (extended to a word) that has the bits that the adversary learned. -/
def decode (A' : Finset (Fin t)) (acc : Fin t → ℕ → Bool) (γ₀ : Word Sg) : Word Sg :=
  if h : ∃ γ : Word Sg, ∀ j ∈ A', ∀ i < nbits Sg j, bit j (γ j) i = acc j i then h.choose else γ₀

/-- The adversary of Theorem B.2. The list contains the pairs `(j, i)` that it still has to
process, and `acc` the bits that it knows. For each pair it asks the query `bitQuery`.
* If the oracle is not the weak one and the answer is `same`, it asks one more query, in which
  every `f_l` is the constant `γ̃⁰_l`, and it stops.
* Otherwise, it learns the bit `b` from the answer, and it goes on.
At the end it runs the finishing phase. -/
def attack (C : Code Sg M) (kind : Kind) (μ₀ μ₁ : M) (A' : Finset (Fin t))
    (w : Fin t → Word Sg × Word Sg) (γ₀ : Word Sg) : (L : List (Fin t × ℕ)) →
    (Fin t → ℕ → Bool) → Algorithm (Tampering Sg) (Answer Sg M) Bool (L.length + 1)
  | [], acc => finish C A' μ₀ (decode A' acc γ₀)
  | (j, i) :: L, acc => .query (bitQuery (w j) j i) fun a =>
      if kind ≠ .weak ∧ a = .same then
        .query (fun l _ => (w j).1 l) fun a' =>
          .output (decide (C.Dec (pick (w j) (decide (a' ≠ .same))) = some μ₀))
      else attack C kind μ₀ μ₁ A' w γ₀ L
        (Function.update acc j (Function.update (acc j) i
          (decide (a = answerOn C kind μ₀ μ₁ (w j).2))))

/-- The pairs `(j, i)`, `j ∈ 𝒜'` in increasing order and `i = 0, …, n_j - 1`. -/
def plan (Sg : Fin t → Type) [∀ j, Fintype (Sg j)] (A' : Finset (Fin t)) : List (Fin t × ℕ) :=
  (A'.sort (· ≤ ·)).flatMap fun j => (List.range (nbits Sg j)).map (Prod.mk j)

lemma mem_plan {A' : Finset (Fin t)} {p : Fin t × ℕ} :
    p ∈ plan Sg A' ↔ p.1 ∈ A' ∧ p.2 < nbits Sg p.1 := by
  obtain ⟨j, i⟩ := p
  simp [plan, List.mem_flatMap]

lemma length_plan (A' : Finset (Fin t)) : (plan Sg A').length = ∑ j ∈ A', nbits Sg j := by
  rw [plan, List.length_flatMap, ← Finset.sum_map_toList]
  have h : (A'.sort (· ≤ ·)).Perm A'.toList := by
    rw [← Multiset.coe_eq_coe, Finset.sort_eq, Finset.coe_toList]
  simpa using (h.map fun j => nbits Sg j).sum_eq

/-! ### The proof -/

/-- The oracle does not self-destruct before the last query: if the flag becomes `dead`, then the
algorithm stops. -/
def Algorithm.AliveBeforeLast {Query Ans Out : Type} (O : Flag → Query → Ans × Flag) :
    {q : ℕ} → Algorithm Query Ans Out q → Flag → Prop
  | _, .output _, _ => True
  | _, .query f next, s => ((O s f).2 = .dead → ∃ o, next (O s f).1 = .output o) ∧
      (next (O s f).1).AliveBeforeLast O (O s f).2

/-- The query `f` sends `γ` to a valid codeword: the oracle stays alive. -/
lemma oracle_valid (C : Code Sg M) (kind : Kind) (μ₀ μ₁ : M) (γ : Word Sg) (f : Tampering Sg)
    (h : C.Valid (f.apply γ)) : oracle kind C.Dec μ₀ μ₁ γ .alive f =
      (if f.apply γ = γ then .same else answerOn C kind μ₀ μ₁ (f.apply γ), .alive) := by
  obtain ⟨μ, hμ⟩ := h
  simp only [oracle, answerOn]
  split_ifs
  · rfl
  · simp [hμ]

lemma pick_valid {C : Code Sg M} {w : Word Sg × Word Sg} {j : Fin t}
    (hw : C.IsWitness j w.1 w.2) (b : Bool) : C.Valid (pick w b) := by
  cases b
  · exact hw.1
  · exact hw.2.1

/-- The fact (∗) in the proof of Theorem B.2: for `r ∉ 𝒜'`, two valid codewords that differ only in
the coordinate `r` have the same message. -/
lemma star (C : Code Sg M) (kind : Kind) {r : Fin t} (hr : r ∉ C.ambFor kind) {γ γ' : Word Sg}
    (h : C.Valid γ) (h' : C.Valid γ') (hl : ∀ l, l ≠ r → γ l = γ' l) : C.Dec γ = C.Dec γ' := by
  by_contra hne
  have hw : C.IsWitness r γ γ' := ⟨h, h', fun e => hne (by rw [e]), hl⟩
  exact hr (hw.mem_ambFor fun _ => hne)

/-- At most two coordinates are not in `𝒜'`. -/
lemma mem_pair {A' : Finset (Fin t)} (hA : t ≤ A'.card + 2) {r l : Fin t} (hrl : r ≠ l)
    (hr : r ∉ A') (hl : l ∉ A') {i : Fin t} (hi : i ∉ A') : i = r ∨ i = l := by
  by_contra hne
  push Not at hne
  have h1 : ({i, r, l} : Finset (Fin t)) ⊆ A'ᶜ := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> simpa
  have h2 := card_le_card h1
  rw [card_compl, Fintype.card_fin, card_eq_three.2 ⟨i, r, l, hne.1, hne.2, hrl, rfl⟩] at h2
  omega

/-- For every `γ ∈ 𝒱 ∩ Γ` we have `Dec(γ) = μ̂_r(γ_r)`, if at most the coordinates `r` and `l` are
not in `𝒜'`. -/
lemma muHat_eq (C : Code Sg M) (kind : Kind) (hA : t ≤ (C.ambFor kind).card + 2) {r l : Fin t}
    (hrl : r ≠ l) (hr : r ∉ C.ambFor kind) (hl : l ∉ C.ambFor kind) {γs γ : Word Sg}
    (hV : InV (C.ambFor kind) γs γ) (hγ : C.Valid γ) :
    muHat C (C.ambFor kind) γs r (γ r) = C.Dec γ := by
  have h : ∃ γ', InV (C.ambFor kind) γs γ' ∧ C.Valid γ' ∧ γ' r = γ r := ⟨γ, hV, hγ, rfl⟩
  rw [muHat, dite_eq_left h]
  obtain ⟨h1, h2, h3⟩ := h.choose_spec
  refine star C kind hl h2 hγ fun i hi => ?_
  by_cases hiA : i ∈ C.ambFor kind
  · rw [h1 i hiA, hV i hiA]
  · rcases mem_pair hA hrl hr hl hiA with rfl | rfl
    · exact h3
    · exact absurd rfl hi

/-- If the adversary asks no query in the finishing phase, then all the points of `𝒱 ∩ Γ` have the
same message. -/
lemma dec_const (C : Code Sg M) (kind : Kind) (hA : t ≤ (C.ambFor kind).card + 2) {γs : Word Sg}
    (hno : ¬((∃ r l, r < l ∧ r ∉ C.ambFor kind ∧ l ∉ C.ambFor kind) ∧
      ∃ p, InV (C.ambFor kind) γs p ∧ ¬ C.Valid p))
    {γ γ' : Word Sg} (hV : InV (C.ambFor kind) γs γ) (hV' : InV (C.ambFor kind) γs γ')
    (h : C.Valid γ) (h' : C.Valid γ') : C.Dec γ = C.Dec γ' := by
  by_cases h2 : ∃ r l, r < l ∧ r ∉ C.ambFor kind ∧ l ∉ C.ambFor kind
  · -- two coordinates `r < l`, and `𝒱 ⊆ Γ`: use the point `(γ*, y, z')`
    obtain ⟨r, l, hrl, hr, hl⟩ := h2
    have hall : ∀ p, InV (C.ambFor kind) γs p → C.Valid p := by
      intro p hp
      by_contra hv
      exact hno ⟨⟨r, l, hrl, hr, hl⟩, p, hp, hv⟩
    have hp : InV (C.ambFor kind) γs (Function.update γ l (γ' l)) := by
      intro j hj
      rw [Function.update_of_ne (show j ≠ l by rintro rfl; exact hl hj)]
      exact hV j hj
    refine (star C kind hl h (hall _ hp) fun i hi => ?_).trans
      (star C kind hr (hall _ hp) h' fun i hi => ?_)
    · rw [Function.update_of_ne hi]
    · by_cases hil : i = l
      · subst hil; rw [Function.update_self]
      · rw [Function.update_of_ne hil]
        by_cases hiA : i ∈ C.ambFor kind
        · rw [hV i hiA, hV' i hiA]
        · rcases mem_pair hA hrl.ne hr hl hiA with e | e
          · exact absurd e hi
          · exact absurd e hil
  · by_cases h1 : ∃ r, r ∉ C.ambFor kind
    · -- one coordinate `r`
      obtain ⟨r, hr⟩ := h1
      refine star C kind hr h h' fun i hi => ?_
      have hiA : i ∈ C.ambFor kind := by
        by_contra hiA
        rcases lt_or_gt_of_ne hi with e | e
        · exact h2 ⟨i, r, e, hiA, hr⟩
        · exact h2 ⟨r, i, e, hr, hiA⟩
      rw [hV i hiA, hV' i hiA]
    · -- no coordinate: the adversary knows the codeword
      push Not at h1
      have : γ = γ' := funext fun i => (hV i (h1 i)).trans (hV' i (h1 i)).symm
      rw [this]

/-- The finishing phase. -/
lemma finish_spec (C : Code Sg M) (kind : Kind) {μ₀ μ₁ : M} (hne : μ₀ ≠ μ₁)
    (hA : t ≤ (C.ambFor kind).card + 2) {γs γ : Word Sg} (hV : InV (C.ambFor kind) γs γ)
    {μ : M} (hγ : C.Dec γ = some μ) (hμ : μ = μ₀ ∨ μ = μ₁) :
    (finish C (C.ambFor kind) μ₀ γs).run (oracle kind C.Dec μ₀ μ₁ γ) .alive = decide (μ = μ₀) ∧
      (finish C (C.ambFor kind) μ₀ γs).AliveBeforeLast (oracle kind C.Dec μ₀ μ₁ γ) .alive := by
  by_cases h : (∃ r l, r < l ∧ r ∉ C.ambFor kind ∧ l ∉ C.ambFor kind) ∧
      ∃ p, InV (C.ambFor kind) γs p ∧ ¬ C.Valid p
  · rw [finish, dite_eq_left h]
    refine ⟨?_, fun _ => ⟨_, rfl⟩, trivial⟩
    obtain ⟨hpV, hpΓ⟩ := h.2.choose_spec
    set p := h.2.choose
    obtain ⟨r, l, hrl, hr, hl⟩ := h.1
    have hhat : ∀ i, i ∉ C.ambFor kind → muHat C (C.ambFor kind) γs i (γ i) = some μ := by
      intro i hi
      rcases mem_pair hA hrl.ne hr hl hi with rfl | rfl
      · rw [muHat_eq C kind hA hrl.ne hr hl hV ⟨μ, hγ⟩, hγ]
      · rw [muHat_eq C kind hA hrl.ne' hl hr hV ⟨μ, hγ⟩, hγ]
    simp only [Algorithm.run]
    rcases hμ with rfl | rfl
    · -- `f(C) = C`
      have hf : (finishQuery C (C.ambFor kind) μ γs p).apply γ = γ := by
        funext i
        by_cases hi : i ∈ C.ambFor kind
        · simp [Tampering.apply, finishQuery, hi]
        · simp [Tampering.apply, finishQuery, hhat i hi]
      simp [oracle, hf]
    · -- `f(C) = p ∉ Γ`
      have hf : (finishQuery C (C.ambFor kind) μ₀ γs p).apply γ = p := by
        funext i
        by_cases hi : i ∈ C.ambFor kind
        · simp [Tampering.apply, finishQuery, hi, hV i hi, hpV i hi]
        · simp [Tampering.apply, finishQuery, hi, hhat i hi, hne.symm]
      have hpγ : p ≠ γ := fun e => hpΓ (e ▸ ⟨μ, hγ⟩)
      have hpD : C.Dec p = none := by
        cases hD : C.Dec p with
        | none => rfl
        | some m => exact absurd ⟨m, hD⟩ hpΓ
      simp [oracle, hf, hpγ, hpD, hne.symm]
  · rw [finish, dite_eq_right h]
    refine ⟨?_, trivial⟩
    simp only [Algorithm.run]
    rw [decide_eq_decide]
    constructor
    · rintro ⟨γ', hV', hD⟩
      have := dec_const C kind hA h hV hV' ⟨μ, hγ⟩ ⟨μ₀, hD⟩
      rw [hγ, hD] at this
      exact Option.some.inj this
    · rintro rfl
      exact ⟨γ, hV, hγ⟩

/-- The learning phase and the finishing phase. -/
lemma attack_spec (C : Code Sg M) (kind : Kind) {μ₀ μ₁ : M} (hne : μ₀ ≠ μ₁)
    (hA : t ≤ (C.ambFor kind).card + 2) (w : Fin t → Word Sg × Word Sg)
    (hw : ∀ j ∈ C.ambFor kind, C.IsWitness j (w j).1 (w j).2)
    (hans : ∀ j ∈ C.ambFor kind,
      answerOn C kind μ₀ μ₁ (w j).1 ≠ answerOn C kind μ₀ μ₁ (w j).2)
    (γ₀ γ : Word Sg) {μ : M} (hγ : C.Dec γ = some μ) (hμ : μ = μ₀ ∨ μ = μ₁) :
    ∀ (L : List (Fin t × ℕ)) (acc : Fin t → ℕ → Bool), (∀ p ∈ L, p.1 ∈ C.ambFor kind) →
      (∀ j ∈ C.ambFor kind, ∀ i < nbits Sg j, (j, i) ∉ L → bit j (γ j) i = acc j i) →
      (attack C kind μ₀ μ₁ (C.ambFor kind) w γ₀ L acc).run (oracle kind C.Dec μ₀ μ₁ γ) .alive =
          decide (μ = μ₀) ∧
        (attack C kind μ₀ μ₁ (C.ambFor kind) w γ₀ L acc).AliveBeforeLast
          (oracle kind C.Dec μ₀ μ₁ γ) .alive := by
  intro L
  induction L with
  | nil =>
    intro acc _ hacc
    have h : ∃ γ' : Word Sg, ∀ j ∈ C.ambFor kind, ∀ i < nbits Sg j, bit j (γ' j) i = acc j i :=
      ⟨γ, fun j hj i hi => hacc j hj i hi (by simp)⟩
    have hV : InV (C.ambFor kind) (decode (C.ambFor kind) acc γ₀) γ := by
      intro j hj
      rw [decode, dite_eq_left h]
      exact bit_inj j fun i hi => (hacc j hj i hi (by simp)).trans (h.choose_spec j hj i hi).symm
    exact finish_spec C kind hne hA hV hγ hμ
  | cons p L ih =>
    obtain ⟨j, i⟩ := p
    intro acc hL hacc
    have hj : j ∈ C.ambFor kind := hL (j, i) (by simp)
    have hf := bitQuery_apply (hw j hj) i γ
    set b := bit j (γ j) i with hb
    have hO := oracle_valid C kind μ₀ μ₁ γ (bitQuery (w j) j i) (hf ▸ pick_valid (hw j hj) b)
    rw [hf] at hO
    simp only [attack, Algorithm.run, Algorithm.AliveBeforeLast, hO, reduceCtorEq, false_implies,
      true_and]
    by_cases hs : kind ≠ .weak ∧
        (if pick (w j) b = γ then (Answer.same : Answer Sg M)
          else answerOn C kind μ₀ μ₁ (pick (w j) b)) = .same
    · -- the answer is `same`, and `C` is one of the two codewords of the witness
      rw [ite_eq_left hs]
      have hC : pick (w j) b = γ := by
        by_contra hC
        obtain ⟨hk, h2⟩ := hs
        rw [ite_eq_right hC] at h2
        cases kind
        · simp [answerOn, lastStep] at h2
        · simp [answerOn, lastStep] at h2
        · exact hk rfl
      have hO' := oracle_valid C kind μ₀ μ₁ γ (fun l _ => (w j).1 l) (hw j hj).1
      have hf' : Tampering.apply (fun l _ => (w j).1 l) γ = (w j).1 := rfl
      rw [hf'] at hO'
      simp only [Algorithm.run, Algorithm.AliveBeforeLast, hO', reduceCtorEq, false_implies,
        true_and, and_true]
      -- the second answer is `same` iff `C = γ̃⁰`
      have hpick : pick (w j) (decide ((if (w j).1 = γ then (Answer.same : Answer Sg M)
          else answerOn C kind μ₀ μ₁ (w j).1) ≠ .same)) = γ := by
        by_cases h0 : (w j).1 = γ
        · simp [h0, pick]
        · have h1 : answerOn C kind μ₀ μ₁ (w j).1 ≠ .same := by
            cases kind
            · simp [answerOn, lastStep]
            · simp [answerOn, lastStep]
            · exact absurd rfl hs.1
          have hbt : b = true := by
            by_contra hbf
            rw [Bool.not_eq_true] at hbf
            rw [hbf] at hC
            exact h0 hC
          rw [hbt] at hC
          simp only [h0, ite_false, h1, ne_eq, not_false_eq_true, decide_true]
          exact hC
      rw [hpick, hγ]
      simp
    · -- the adversary learns the bit `b`
      rw [ite_eq_right hs]
      have hans' : (if pick (w j) b = γ then (Answer.same : Answer Sg M)
          else answerOn C kind μ₀ μ₁ (pick (w j) b)) = answerOn C kind μ₀ μ₁ (pick (w j) b) := by
        by_cases hC : pick (w j) b = γ
        · have hk : kind = .weak := by
            by_contra hk
            exact hs ⟨hk, by simp [hC]⟩
          subst hk
          rw [ite_eq_left hC, hC]
          simp [answerOn, lastStep, hγ, hμ]
        · rw [ite_eq_right hC]
      have hlearn : decide (answerOn C kind μ₀ μ₁ (pick (w j) b) =
          answerOn C kind μ₀ μ₁ (w j).2) = b := by
        cases b
        · simpa [pick] using hans j hj
        · simp [pick]
      rw [hans', hlearn]
      refine ih _ (fun p hp => hL p (List.mem_cons_of_mem _ hp)) fun j' hj' i' hi' hn => ?_
      by_cases e : j' = j
      · subst e
        rw [Function.update_self]
        by_cases e' : i' = i
        · subst e'; rw [Function.update_self]
        · rw [Function.update_of_ne e']
          exact hacc _ hj' i' hi' (by simp [e', hn])
      · rw [Function.update_of_ne e]
        exact hacc _ hj' i' hi' (by simp [e, hn])

/-- Theorem B.2, for a fixed deterministic adversary. Let `𝒜' = C.ambFor kind`, and for every
`j ∈ 𝒜'` fix a witness `w j`, with two different messages if the oracle is not the super-strong one.
For the weak oracle, assume moreover that `{μ₀, μ₁} ≠ 𝒲_j` for every `j ∈ 𝒜'`. If `|𝒜'| ≥ t - 2`,
then there is an adversary with at most `1 + ∑_{j ∈ 𝒜'} n_j` queries that outputs `1` (`true`) if
the oracle holds a codeword of `μ₀`, and `0` (`false`) if it holds a codeword of `μ₁`; and the
oracle never self-destructs before the last query. -/
theorem attack_deterministic (C : Code Sg M) (kind : Kind) {μ₀ μ₁ : M} (hne : μ₀ ≠ μ₁)
    (w : Fin t → Word Sg × Word Sg)
    (hw : ∀ j ∈ C.ambFor kind, C.IsWitness j (w j).1 (w j).2)
    (hmsg : kind ≠ .superStrong → ∀ j ∈ C.ambFor kind, C.Dec (w j).1 ≠ C.Dec (w j).2)
    (hweak : kind = .weak → ∀ j ∈ C.ambFor kind,
      ({some μ₀, some μ₁} : Set (Option M)) ≠ {C.Dec (w j).1, C.Dec (w j).2})
    (hA : t ≤ (C.ambFor kind).card + 2) :
    ∃ a : Algorithm (Tampering Sg) (Answer Sg M) Bool (1 + ∑ j ∈ C.ambFor kind, nbits Sg j),
      ∀ γ, (C.Dec γ = some μ₀ → a.run (oracle kind C.Dec μ₀ μ₁ γ) .alive = true) ∧
        (C.Dec γ = some μ₁ → a.run (oracle kind C.Dec μ₀ μ₁ γ) .alive = false) ∧
        (C.Dec γ = some μ₀ ∨ C.Dec γ = some μ₁ →
          a.AliveBeforeLast (oracle kind C.Dec μ₀ μ₁ γ) .alive) := by
  rw [add_comm, ← length_plan]
  by_cases hγ₀ : Nonempty (Word Sg)
  swap
  · exact ⟨.output true, fun γ => absurd ⟨γ⟩ hγ₀⟩
  obtain ⟨γ₀⟩ := hγ₀
  -- the two answers are different
  have hans : ∀ j ∈ C.ambFor kind,
      answerOn C kind μ₀ μ₁ (w j).1 ≠ answerOn C kind μ₀ μ₁ (w j).2 := by
    intro j hj
    obtain ⟨⟨m, hm⟩, ⟨m', hm'⟩, hγne, -⟩ := hw j hj
    cases kind
    · simpa [answerOn, lastStep] using hγne
    · have := hmsg (by simp) j hj
      rw [hm, hm'] at this
      simpa [answerOn, lastStep, hm, hm'] using this
    · have h1 := hmsg (by simp) j hj
      have h2 := hweak rfl j hj
      rw [hm, hm'] at h1 h2
      have h1' : m ≠ m' := fun e => h1 (by rw [e])
      simp only [answerOn, lastStep, hm, hm', Option.getD_some]
      split_ifs with h3 h4 h4
      · exfalso
        apply h2
        rcases h3 with rfl | rfl <;> rcases h4 with rfl | rfl
        · exact absurd rfl h1'
        · rfl
        · exact Set.pair_comm _ _
        · exact absurd rfl h1'
      · simp
      · simp
      · simpa using h1'
  refine ⟨attack C kind μ₀ μ₁ (C.ambFor kind) w γ₀ (plan Sg (C.ambFor kind)) fun _ _ => false,
    fun γ => ?_⟩
  have key := fun (μ : M) (hγ : C.Dec γ = some μ) (hμ : μ = μ₀ ∨ μ = μ₁) =>
    attack_spec C kind hne hA w hw hans γ₀ γ hγ hμ (plan Sg (C.ambFor kind)) (fun _ _ => false)
      (fun p hp => (mem_plan.1 hp).1) fun j hj i hi hn => absurd (mem_plan.2 ⟨hj, hi⟩) hn
  refine ⟨fun h => ?_, fun h => ?_, ?_⟩
  · simpa using (key _ h (.inl rfl)).1
  · simpa [hne.symm] using (key _ h (.inr rfl)).1
  · rintro (h | h)
    · exact (key _ h (.inl rfl)).2
    · exact (key _ h (.inr rfl)).2

end

end Paper
