/-
# Rounds of alternating extraction: bookkeeping

The proofs of [Chattopadhyay16, Lemmas 3.1.1, 3.2.1, 3.3.1] are long sequences of the same move:
with `A ↔ C ↔ B` (`A` = the variables of one side, `B` = those of the other side, `C` = what has
been fixed so far),

1. fix some variables `F` of the source's side (they cost entropy on that side only, and do not
   change the distribution of a seed of the other side: `dev_add_other`);
2. extract `V = Ext(X, S)` from a source `X` of one side with a seed `S` of the other side;
   `V` is then close to uniform even given all variables of the seed's side (`round`);
3. fix some variables `G` of the seed's side (free for `V`).

The new conditioning is `((C, F), G)` and the chain `A ↔ ((C, F), G) ↔ B` still holds
(`markov_step`). "`V` is a function of `(A, C)`" is `Side A C V`, "`V` is fixed by `C`" is
`Det C V`.

We also record how a change of weights `P' ≤ P` (from `exists_cap`) moves distances and
min-entropies.
-/
import Pseudorandom.CB.Step
import Pseudorandom.Prob.Sub

open Finset

namespace Prob

section Side

variable {Ω α ζ ζ' γ γ' γ'' : Type*}

/-- `V` is a function of `(W, C)`. -/
def Side (W : Ω → α) (C : Ω → ζ) (V : Ω → γ) : Prop := ∃ g : α → ζ → γ, ∀ ω, V ω = g (W ω) (C ω)

/-- `V` is a function of `C` (it is fixed once `C` is fixed). -/
def Det (C : Ω → ζ) (V : Ω → γ) : Prop := ∃ g : ζ → γ, ∀ ω, V ω = g (C ω)

lemma det_self (C : Ω → ζ) (f : ζ → γ) : Det C (fun ω => f (C ω)) := ⟨f, fun _ => rfl⟩

lemma det_const (C : Ω → ζ) (x : γ) : Det C (fun _ : Ω => x) := ⟨fun _ => x, fun _ => rfl⟩

lemma side_self (W : Ω → α) (C : Ω → ζ) (f : α → γ) : Side W C (fun ω => f (W ω)) :=
  ⟨fun a _ => f a, fun _ => rfl⟩

lemma Det.side {C : Ω → ζ} {V : Ω → γ} (W : Ω → α) (h : Det C V) : Side W C V := by
  obtain ⟨g, hg⟩ := h; exact ⟨fun _ c => g c, hg⟩

lemma Side.app2 {W : Ω → α} {C : Ω → ζ} {V : Ω → γ} {V' : Ω → γ'} (f : γ → γ' → γ'')
    (h : Side W C V) (h' : Side W C V') : Side W C (fun ω => f (V ω) (V' ω)) := by
  obtain ⟨g, hg⟩ := h; obtain ⟨g', hg'⟩ := h'
  exact ⟨fun a c => f (g a c) (g' a c), fun ω => by simp only [hg, hg']⟩

lemma Side.map {W : Ω → α} {C : Ω → ζ} {V : Ω → γ} (f : γ → γ') (h : Side W C V) :
    Side W C (fun ω => f (V ω)) := by
  obtain ⟨g, hg⟩ := h; exact ⟨fun a c => f (g a c), fun ω => by simp only [hg]⟩

lemma Det.app2 {C : Ω → ζ} {V : Ω → γ} {V' : Ω → γ'} (f : γ → γ' → γ'')
    (h : Det C V) (h' : Det C V') : Det C (fun ω => f (V ω) (V' ω)) := by
  obtain ⟨g, hg⟩ := h; obtain ⟨g', hg'⟩ := h'
  exact ⟨fun c => f (g c) (g' c), fun ω => by simp only [hg, hg']⟩

lemma Det.map {C : Ω → ζ} {V : Ω → γ} (f : γ → γ') (h : Det C V) : Det C (fun ω => f (V ω)) := by
  obtain ⟨g, hg⟩ := h; exact ⟨fun c => f (g c), fun ω => by simp only [hg]⟩

lemma Side.pi {ι : Type*} {W : Ω → α} {C : Ω → ζ} {V : ι → Ω → γ} (h : ∀ i, Side W C (V i)) :
    Side W C (fun ω i => V i ω) := by
  choose g hg using h
  exact ⟨fun a c i => g i a c, fun ω => funext fun i => hg i ω⟩

lemma Det.pi {ι : Type*} {C : Ω → ζ} {V : ι → Ω → γ} (h : ∀ i, Det C (V i)) :
    Det C (fun ω i => V i ω) := by
  choose g hg using h
  exact ⟨fun c i => g i c, fun ω => funext fun i => hg i ω⟩

/-- A family that is a function of `(W, C)` on the indices where `p` holds and a constant elsewhere. -/
lemma Side.pi_ite {ι : Type*} {W : Ω → α} {C : Ω → ζ} (V : ι → Ω → γ) (p : ι → Prop)
    [DecidablePred p] (d : ι → γ) (h : ∀ i, p i → Side W C (V i)) :
    Side W C (fun ω i => if p i then V i ω else d i) := by
  refine Side.pi (V := fun i ω => if p i then V i ω else d i) fun i => ?_
  by_cases hi : p i
  · simpa only [hi, if_true] using h i hi
  · simpa only [hi, if_false] using (det_const C (d i)).side W

lemma Side.refine {W : Ω → α} {C : Ω → ζ} {C' : Ω → ζ'} {V : Ω → γ} (hC : Det C' C)
    (h : Side W C V) : Side W C' V := by
  obtain ⟨π, hπ⟩ := hC; obtain ⟨g, hg⟩ := h
  exact ⟨fun a c' => g a (π c'), fun ω => by rw [hg, hπ]⟩

lemma Det.refine {C : Ω → ζ} {C' : Ω → ζ'} {V : Ω → γ} (hC : Det C' C) (h : Det C V) :
    Det C' V := by
  obtain ⟨π, hπ⟩ := hC; obtain ⟨g, hg⟩ := h
  exact ⟨fun c' => g (π c'), fun ω => by rw [hg, hπ]⟩

lemma det_step_C {C : Ω → ζ} {F : Ω → γ} {G : Ω → γ'} :
    Det (fun ω => ((C ω, F ω), G ω)) C := ⟨fun p => p.1.1, fun _ => rfl⟩

lemma det_step_F {C : Ω → ζ} {F : Ω → γ} {G : Ω → γ'} :
    Det (fun ω => ((C ω, F ω), G ω)) F := ⟨fun p => p.1.2, fun _ => rfl⟩

lemma det_step_G {C : Ω → ζ} {F : Ω → γ} {G : Ω → γ'} :
    Det (fun ω => ((C ω, F ω), G ω)) G := ⟨fun p => p.2, fun _ => rfl⟩

end Side

variable {Ω α β ζ φ γ ν σ ρ : Type*} [Fintype Ω] [Fintype α] [DecidableEq α] [Fintype β]
  [DecidableEq β] [Fintype ζ] [DecidableEq ζ] [Fintype φ] [DecidableEq φ] [Fintype γ]
  [DecidableEq γ] [Fintype ν] [DecidableEq ν] [Fintype σ] [DecidableEq σ] [Fintype ρ]
  [DecidableEq ρ]


/-- The sides `A' = (A, Z)` and `B' = (B, Z)` satisfy `A' ↔ Z ↔ B'` when `A ↔ Z ↔ B`. Used when
the inputs of the correlation breaker are functions of a side and of the fixings `Z`. -/
lemma markov_with_cond {P : Ω → ℝ} {A : Ω → α} {Z : Ω → ζ} {B : Ω → β} (hM : Markov P A Z B) :
    Markov P (fun ω => (A ω, Z ω)) Z (fun ω => (B ω, Z ω)) :=
  markov_fn_right (fun _ z => z) (markov_fn_left (fun _ z => z) hM)

/-- Functions of the two sides of a Markov chain form a Markov chain. -/
lemma markov_side {P : Ω → ℝ} {A : Ω → α} {Z : Ω → ζ} {B : Ω → β} (hM : Markov P A Z B)
    {X : Ω → φ} {Y : Ω → γ} (hX : Side A Z X) (hY : Side B Z Y) : Markov P X Z Y := by
  obtain ⟨gx, hgx⟩ := hX; obtain ⟨gy, hgy⟩ := hY
  intro z
  refine indep_congr_ae (X := fun ω => (fun a => gx a z) (A ω))
    (Y := fun ω => (fun b => gy b z) (B ω)) (fun ω hω => ?_) (fun ω hω => ?_)
    (indep_comp (fun a => gx a z) (fun b => gy b z) (hM z))
  · simp [hgx ω, (fib_ne_zero hω).1]
  · simp [hgy ω, (fib_ne_zero hω).1]

/-- Fixing `F` (a function of `(A, C)`) and then `G` (a function of `(B, C)`) keeps the chain. -/
lemma markov_step {P : Ω → ℝ} (hP : ∀ ω, 0 ≤ P ω) {A : Ω → α} {C : Ω → ζ} {B : Ω → β}
    (hM : Markov P A C B) {F : Ω → φ} {G : Ω → γ} (hF : Side A C F) (hG : Side B C G) :
    Markov P A (fun ω => ((C ω, F ω), G ω)) B := by
  obtain ⟨f, hf⟩ := hF; obtain ⟨g, hg⟩ := hG
  have h1 := markov_fix_left hP f hM
  have e1 : (fun ω => (C ω, f (A ω) (C ω))) = fun ω => (C ω, F ω) :=
    funext fun ω => by rw [hf]
  rw [e1] at h1
  have h2 := markov_fix_right hP (fun b (cf : ζ × φ) => g b cf.1) h1
  have e2 : (fun ω => ((C ω, F ω), (fun b (cf : ζ × φ) => g b cf.1) (B ω) (C ω, F ω))) =
      fun ω => ((C ω, F ω), G ω) := funext fun ω => by simp [hg]
  rwa [e2] at h2

/-- Fixing variables of the other side does not change the distance of `S` to uniform. -/
lemma dev_add_other [Nonempty σ] {P : Ω → ℝ} (hP : ∀ ω, 0 ≤ P ω) {A : Ω → α} {C : Ω → ζ}
    {B : Ω → β} (hM : Markov P A C B) {S : Ω → σ} (hS : Side B C S) {F : Ω → φ}
    (hF : Side A C F) : dev P S (fun ω => (C ω, F ω)) = dev P S C := by
  rw [dev_congr_cond (Z := fun ω => (F ω, C ω)) P S (fun p => (p.2, p.1)) (fun p => (p.2, p.1))
    (fun _ => rfl) (fun _ => rfl), dev_pair, dev_eq_sum_sdU P S C]
  refine sum_congr rfl fun c _ => ?_
  rw [dev_eq_sum_sdU]
  exact sum_sdU_fib_indep (fib_nonneg hP C c) (markov_side hM hF hS c)

/-- **One round**: fix `F` on the source's side, extract `Ext(X, S)`, fix `G` on the seed's side.
The seed's distance `D` is absolute. -/
theorem round [Nonempty ν] [Nonempty σ] [Nonempty ρ] {P : Ω → ℝ} (hP : ∀ ω, 0 ≤ P ω)
    {A : Ω → α} {C : Ω → ζ} {B : Ω → β} (hM : Markov P A C B) {X : Ω → ν} (hX : Side A C X)
    {S : Ω → σ} (hS : Side B C S) {F : Ω → φ} (hF : Side A C F) {G : Ω → γ} (hG : Side B C G)
    {E : ν → σ → ρ} {k s ε D : ℝ} (hε : 0 ≤ ε) (hE : IsSExt E k ε) (hD : dev P S C ≤ D)
    (hH : CondMinEnt P X (fun ω => (C ω, F ω)) (k + s)) :
    dev P (fun ω => E (X ω) (S ω)) (fun ω => ((C ω, F ω), G ω)) ≤
      (ε + 2 ^ (-s)) * mass P + D := by
  obtain ⟨gx, hgx⟩ := hX; obtain ⟨gs, hgs⟩ := hS; obtain ⟨gg, hgg⟩ := hG
  obtain ⟨f, hf⟩ := hF
  set C1 : Ω → ζ × φ := fun ω => (C ω, F ω) with hC1
  have hM1 : Markov P A C1 B := by
    have h1 := markov_fix_left hP f hM
    have e1 : (fun ω => (C ω, f (A ω) (C ω))) = C1 := funext fun ω => by simp only [hC1, hf]
    rwa [e1] at h1
  have hD1 : dev P (fun ω => (fun b (c1 : ζ × φ) => gs b c1.1) (B ω) (C1 ω)) C1 ≤ D := by
    have e : (fun ω => (fun b (c1 : ζ × φ) => gs b c1.1) (B ω) (C1 ω)) = S :=
      funext fun ω => by simp [hC1, hgs]
    rw [e, hC1, dev_add_other hP hM ⟨gs, hgs⟩ ⟨f, hf⟩]; exact hD
  have hH1 : CondMinEnt P (fun ω => (fun a (c1 : ζ × φ) => gx a c1.1) (A ω) (C1 ω)) C1 (k + s) := by
    have e : (fun ω => (fun a (c1 : ζ × φ) => gx a c1.1) (A ω) (C1 ω)) = X :=
      funext fun ω => by simp [hC1, hgx]
    rw [e]; exact hH
  have key := ext_step hP hM1 (fun a (c1 : ζ × φ) => gx a c1.1) (fun b (c1 : ζ × φ) => gs b c1.1)
    hε hE hD1 hH1
  have e : (fun ω => E ((fun a (c1 : ζ × φ) => gx a c1.1) (A ω) (C1 ω))
      ((fun b (c1 : ζ × φ) => gs b c1.1) (B ω) (C1 ω))) = fun ω => E (X ω) (S ω) :=
    funext fun ω => by simp [hC1, hgx, hgs]
  rw [e] at key
  refine le_trans (dev_le_of_ae (fun p : (ζ × φ) × β => (p.1, gg p.2 p.1.1)) fun ω _ => ?_) key
  simp [hC1, hgg]

/-- Fixing a variable of the other side keeps the conditional min-entropy. -/
lemma cme_other [Nonempty ν] {P : Ω → ℝ} (hP : ∀ ω, 0 ≤ P ω) {A : Ω → α} {C : Ω → ζ}
    {B : Ω → β} (hM : Markov P A C B) {X : Ω → ν} (hX : Side A C X) {G : Ω → γ}
    (hG : Side B C G) {k : ℝ} (h : CondMinEnt P X C k) :
    CondMinEnt P X (fun ω => (C ω, G ω)) k :=
  condMinEnt_markov hP (markov_side hM hX hG) h

/-- After a round `C ↦ ((C, F), G)`: a variable of `F`'s side loses the size of `F`. -/
lemma cme_step_same [Nonempty ν] {P : Ω → ℝ} (hP : ∀ ω, 0 ≤ P ω) {A : Ω → α} {C : Ω → ζ}
    {B : Ω → β} (hM : Markov P A C B) {X : Ω → ν} (hX : Side A C X) {F : Ω → φ}
    (hF : Side A C F) {G : Ω → γ} (hG : Side B C G) {k LF : ℝ}
    (hc : (Fintype.card φ : ℝ) ≤ 2 ^ LF) (h : CondMinEnt P X C k) :
    CondMinEnt P X (fun ω => ((C ω, F ω), G ω)) (k - LF) := by
  have hM1 : Markov P A (fun ω => (C ω, F ω)) B := by
    obtain ⟨f, hf⟩ := hF
    have h1 := markov_fix_left hP f hM
    have e1 : (fun ω => (C ω, f (A ω) (C ω))) = fun ω => (C ω, F ω) :=
      funext fun ω => by rw [hf]
    rwa [e1] at h1
  exact cme_other hP hM1 (hX.refine ⟨fun p => p.1, fun _ => rfl⟩)
    (hG.refine ⟨fun p => p.1, fun _ => rfl⟩) (condMinEnt_pair hP F hc h)

/-- After a round `C ↦ ((C, F), G)`: a variable of `G`'s side loses the size of `G`. -/
lemma cme_step_other [Nonempty ν] {P : Ω → ℝ} (hP : ∀ ω, 0 ≤ P ω) {A : Ω → α} {C : Ω → ζ}
    {B : Ω → β} (hM : Markov P A C B) {Y : Ω → ν} (hY : Side B C Y) {F : Ω → φ}
    (hF : Side A C F) {G : Ω → γ} {k LG : ℝ} (hc : (Fintype.card γ : ℝ) ≤ 2 ^ LG)
    (h : CondMinEnt P Y C k) :
    CondMinEnt P Y (fun ω => ((C ω, F ω), G ω)) (k - LG) :=
  condMinEnt_pair hP G hc (cme_other hP (markov_symm hM) hY hF h)

/-- Smaller weights with at least half the mass: min-entropy drops by at most one bit. -/
lemma condMinEnt_le_weights {P P' : Ω → ℝ} {X : Ω → ν} {Z : Ω → ζ} {k : ℝ}
    (h0 : ∀ ω, 0 ≤ P' ω) (h1 : ∀ ω, P' ω ≤ P ω) (hm : mass P ≤ 2 * mass P')
    (h : CondMinEnt P X Z k) : CondMinEnt P' X Z (k - 1) := by
  obtain ⟨b, hb, hs⟩ := h
  refine ⟨b, fun x z => le_trans ?_ (hb x z), ?_⟩
  · unfold law; exact sum_le_sum fun ω _ => by split_ifs <;> simp [h1 ω]
  · have e : (2 : ℝ) ^ (-(k - 1)) = 2 ^ (-k) * 2 := by
      rw [show -(k - 1) = -k + 1 by ring, Real.rpow_add (by norm_num), Real.rpow_one]
    rw [e]
    have : (0 : ℝ) ≤ 2 ^ (-k) := by positivity
    nlinarith

/-- Smaller weights: the distance grows by at most the lost mass. -/
lemma dev_le_weights [Nonempty ρ] {P P' : Ω → ℝ} (h1 : ∀ ω, P' ω ≤ P ω) (R : Ω → ρ)
    (Z : Ω → ζ) : dev P' R Z ≤ dev P R Z + (mass P - mass P') := by
  have := dev_lipschitz P' P R Z
  have e : ∑ ω, |P' ω - P ω| = mass P - mass P' := by
    rw [← sum_abs_sub_of_le h1]; exact sum_congr rfl fun ω _ => abs_sub_comm _ _
  linarith

/-- Back to the larger weights. -/
lemma dev_le_weights' [Nonempty ρ] {P P' : Ω → ℝ} (h1 : ∀ ω, P' ω ≤ P ω) (R : Ω → ρ)
    (Z : Ω → ζ) : dev P R Z ≤ dev P' R Z + (mass P - mass P') := by
  have := dev_lipschitz P P' R Z
  rw [sum_abs_sub_of_le h1] at this; exact this

end Prob
