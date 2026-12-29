/-
# The group `SL₂(F_q)`, `q` a power of 2 (App. C.3 and C.5.3)

* `card_SL2`: `|G| = q³ − q`;
* `sl2_generation` (Lemma C.11), `sl2_quasirandom` (Proposition C.12);
* `conj_normal_form` (Lemma C.18), `class_mul_class` (Lemma C.19).
-/
import CnmcLean.Explicit.Mixing

open Finset Matrix

namespace Cnmc

namespace Explicit

/-- `SL₂(F)`. -/
abbrev SL2 (F : Type*) [CommRing F] := Matrix.SpecialLinearGroup (Fin 2) F

section Card

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

lemma card_SL2 : Fintype.card (SL2 F) = Fintype.card F ^ 3 - Fintype.card F := by
  rw [← Nat.card_eq_fintype_card, Matrix.card_SL_field]
  set q := Fintype.card F
  have hq : 2 ≤ q := Fintype.one_lt_card
  simp only [Fin.prod_univ_two, Fin.val_zero, Fin.val_one, pow_zero, pow_one]
  obtain ⟨r, hr⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
  rw [hr]
  have h1 : (r + 1) ^ 2 - 1 = r * (r + 2) := by
    rw [Nat.sub_eq_iff_eq_add (Nat.one_le_pow _ _ (by omega))]; ring
  have h2 : (r + 1) ^ 2 - (r + 1) = r * (r + 1) := by
    rw [Nat.sub_eq_iff_eq_add (Nat.le_self_pow (by norm_num) _)]; ring
  have h3 : (r + 1) ^ 3 - (r + 1) = r * (r + 2) * (r + 1) := by
    rw [Nat.sub_eq_iff_eq_add (Nat.le_self_pow (by norm_num) _)]; ring
  rw [h1, h2, h3, Nat.add_sub_cancel]
  refine Nat.div_eq_of_eq_mul_left (by omega) (by ring)

end Card

section Generation

variable {F : Type*} [Field F]

/-- The matrix `(a b; c d)` of determinant 1. -/
def mk2 (a b c d : F) (h : a * d - b * c = 1) : SL2 F :=
  ⟨!![a, b; c, d], by rw [Matrix.det_fin_two]; exact h⟩

section
variable (a b c d : F) (h : a * d - b * c = 1)
lemma mk2_00 : (mk2 a b c d h).1 0 0 = a := rfl
lemma mk2_01 : (mk2 a b c d h).1 0 1 = b := rfl
lemma mk2_10 : (mk2 a b c d h).1 1 0 = c := rfl
lemma mk2_11 : (mk2 a b c d h).1 1 1 = d := rfl
end

/-- `u_t`, upper unitriangular. -/
def uu (t : F) : SL2 F := mk2 1 t 0 1 (by ring)

/-- Lower unitriangular. -/
def ll (t : F) : SL2 F := mk2 1 0 t 1 (by ring)

/-- `𝗐 = (0 1; -1 0)`. -/
def ww : SL2 F := mk2 0 1 (-1) 0 (by ring)

/-- `diag(s, s⁻¹)`. -/
def dd (s : F) (hs : s ≠ 0) : SL2 F := mk2 s 0 0 s⁻¹ (by field_simp; ring)

lemma sl2_ext {g h : SL2 F} (h00 : g.1 0 0 = h.1 0 0) (h01 : g.1 0 1 = h.1 0 1)
    (h10 : g.1 1 0 = h.1 1 0) (h11 : g.1 1 1 = h.1 1 1) : g = h := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> assumption

lemma sl2_det (g : SL2 F) : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := by
  have := g.2; rwa [Matrix.det_fin_two] at this

lemma mul_val (g h : SL2 F) (i j : Fin 2) :
    (g * h).1 i j = g.1 i 0 * h.1 0 j + g.1 i 1 * h.1 1 j := by
  simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Entries of explicit products in `SL₂`. -/
macro "sl2_entries" : tactic => `(tactic|
  simp only [mul_val, uu, ll, ww, dd, mk2_00, mk2_01, mk2_10, mk2_11])

lemma uu_add (s t : F) : uu s * uu t = uu (s + t) := by
  apply sl2_ext <;> sl2_entries <;> ring

lemma ww_conj (t : F) : ww * uu t = ll (-t) * ww := by
  apply sl2_ext <;> sl2_entries <;> ring

lemma dd_uu (s : F) (hs : s ≠ 0) (t : F) : dd s hs * uu t = uu (s ^ 2 * t) * dd s hs := by
  apply sl2_ext <;> sl2_entries <;> field_simp <;> ring

/-- Lemma C.11 (generation): a subgroup that contains `U⁺` and `U⁻` is everything. -/
lemma sl2_generation (N : Subgroup (SL2 F)) (h1 : ∀ t, uu t ∈ N) (h2 : ∀ t, ll t ∈ N) :
    N = ⊤ := by
  have key : ∀ g : SL2 F, g.1 1 0 ≠ 0 → g ∈ N := by
    intro g hc
    have hd := sl2_det g
    have : g = uu ((g.1 0 0 - 1) / g.1 1 0) * ll (g.1 1 0) * uu ((g.1 1 1 - 1) / g.1 1 0) := by
      apply sl2_ext
      · sl2_entries; field_simp; ring
      · sl2_entries; field_simp; linear_combination -hd
      · sl2_entries; ring
      · sl2_entries; field_simp; ring
    rw [this]
    exact N.mul_mem (N.mul_mem (h1 _) (h2 _)) (h1 _)
  rw [eq_top_iff]
  intro g _
  by_cases hc : g.1 1 0 = 0
  · have hd := sl2_det g
    have ha : g.1 0 0 ≠ 0 := by
      intro h; rw [h, hc] at hd; simp at hd
    have : ll 1 * g ∈ N := key _ (by sl2_entries; simpa [hc] using ha)
    simpa using N.mul_mem (N.inv_mem (h2 1)) this
  · exact key g hc

end Generation

section Quasi

variable (F : Type*) [Field F] [Fintype F] [DecidableEq F] [CharP F 2]

/-- A nontrivial character of `(F, +)` with values `±1` (the paper decomposes `W` into the
spaces `W_ψ` of all the characters `ψ`; one character is enough here). -/
lemma exists_sign_char : ∃ ψ : F → ℝ, ψ 0 = 1 ∧ (∀ x y, ψ (x + y) = ψ x * ψ y) ∧ ψ 1 = -1 := by
  let := ZMod.algebra F 2
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one (ZMod 2) (V := F) (one_ne_zero)
  have hz : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  refine ⟨fun x => if f x = 0 then 1 else -1, by simp, fun x y => ?_, by simp [hf]⟩
  have h2 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases hz (f x) with h | h <;> rcases hz (f y) with h' | h' <;> simp [h, h', h2]

variable {F}

lemma sum_sign_char {ψ : F → ℝ} (h0 : ψ 0 = 1) (hadd : ∀ x y, ψ (x + y) = ψ x * ψ y)
    (h1 : ψ 1 = -1) (t : F) : ∑ a, ψ (a * t) = if t = 0 then (Fintype.card F : ℝ) else 0 := by
  split_ifs with ht
  · simp [ht, h0]
  · have : ∑ a, ψ (a * t) = ∑ a, ψ ((a + t⁻¹) * t) :=
      (Fintype.sum_equiv (Equiv.addRight t⁻¹) _ _ (fun a => rfl)).symm
    have e : ∀ a, ψ ((a + t⁻¹) * t) = - ψ (a * t) := by
      intro a; rw [add_mul, inv_mul_cancel₀ ht, hadd, h1]; ring
    simp only [e, Finset.sum_neg_distrib] at this
    linarith

/-- Proposition C.12 (quasirandomness): `D_G ≥ q − 1`. -/
theorem sl2_quasirandom : IsQuasirandom (SL2 F) (Fintype.card F - 1) := by
  intro W hW hmean hne
  obtain ⟨ψ, h0, hadd, h1⟩ := exists_sign_char F
  have hq : (Fintype.card F : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hsum := sum_sign_char h0 hadd h1
  -- unnormalised projections
  set P : F → (SL2 F → ℝ) → (SL2 F → ℝ) := fun a φ => fun x => ∑ t, ψ (a * t) * φ (x * uu t)
  have hPW : ∀ a, ∀ φ ∈ W, P a φ ∈ W := by
    intro a φ hφ
    have : P a φ = ∑ t, ψ (a * t) • (fun x => φ (x * uu t)) := by
      ext x; simp [P]
    rw [this]
    exact W.sum_mem fun t _ => W.smul_mem _ (hW _ _ hφ)
  have hψsq : ∀ x, ψ x * ψ x = 1 := by
    intro x; rw [← hadd, CharTwo.add_self_eq_zero, h0]
  have hPe : ∀ a φ s x, P a φ (x * uu s) = ψ (a * s) * P a φ x := by
    intro a φ s x
    simp only [P, Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.addLeft s) _ _ fun t => ?_
    simp only [Equiv.coe_addLeft, mul_add, hadd]
    rw [← uu_add, mul_assoc]
    linear_combination -(ψ (a * t) * φ (x * (uu s * uu t))) * hψsq (a * s)
  have hid : ∀ φ x, ∑ a, P a φ x = Fintype.card F * φ x := by
    intro φ x
    simp only [P]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, hsum]
    simp [show uu (0 : F) = 1 from sl2_ext rfl rfl rfl rfl]
  -- some nontrivial character occurs
  obtain ⟨a, ha, φ, hφ, hv⟩ : ∃ a : F, a ≠ 0 ∧ ∃ φ ∈ W, P a φ ≠ 0 := by
    by_contra hcon
    push Not at hcon
    let N : Subgroup (SL2 F) :=
      { carrier := {g | ∀ φ ∈ W, ∀ x, φ (x * g) = φ x}
        one_mem' := by intro φ _ x; simp
        mul_mem' := by
          intro g h hg hh φ hφ x
          rw [← mul_assoc, hh φ hφ, hg φ hφ]
        inv_mem' := by
          intro g hg φ hφ x
          have := hg φ hφ (x * g⁻¹)
          simpa using this.symm }
    have hN1 : ∀ t, uu t ∈ N := by
      intro t φ hφ x
      have e : ∀ x, P 0 φ x = Fintype.card F * φ x := by
        intro x
        rw [← hid φ x, ← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : F))]
        rw [Finset.sum_eq_zero, zero_add]
        intro b hb
        rw [hcon b (Finset.ne_of_mem_erase hb) φ hφ]; rfl
      have := hPe 0 φ t x
      rw [e, e, zero_mul, h0, one_mul] at this
      exact mul_left_cancel₀ hq this
    have hN2 : ∀ t, ll t ∈ N := by
      intro t φ hφ x
      have e : ll t = ww * uu (-t) * ww⁻¹ := by
        rw [ww_conj, neg_neg, mul_inv_cancel_right]
      have := hN1 (-t) _ (hW ww⁻¹ φ hφ) (x * ww)
      simp only [e, ← mul_assoc]
      simpa using this
    have htop := sl2_generation N hN1 hN2
    apply hne
    rw [Submodule.eq_bot_iff]
    intro φ hφ
    have hconst : ∀ x, φ x = φ 1 := by
      intro x
      have : x ∈ N := by rw [htop]; trivial
      simpa using this φ hφ 1
    have hs := hmean φ hφ
    rw [Finset.sum_congr rfl fun x _ => hconst x] at hs
    simp at hs
    ext x; rw [hconst x, hs]; rfl
  set v := P a φ
  have hvW : v ∈ W := hPW a φ hφ
  -- transport by the torus
  have hsq : ∀ b : {b : F // b ≠ 0}, ∃ s : F, s ≠ 0 ∧ a * s ^ 2 = b := by
    rintro ⟨b, hb⟩
    obtain ⟨s, hs⟩ := FiniteField.isSquare_of_char_two (ringChar.eq F 2) (b / a)
    refine ⟨s, ?_, ?_⟩
    · rintro rfl
      have := div_ne_zero hb ha
      simp [hs] at this
    · simp only [sq, ← hs]; field_simp
  choose s hs hsb using hsq
  set w : {b : F // b ≠ 0} → W := fun b =>
    ⟨fun x => v (x * (dd (s b) (hs b))⁻¹), hW _ _ hvW⟩
  have hw0 : ∀ b, w b ≠ 0 := by
    intro b h
    apply hv
    ext x
    have := congrFun (congrArg Subtype.val h) (x * dd (s b) (hs b))
    simpa [w] using this
  have hwe : ∀ b t x, (w b).1 (x * uu t) = ψ (b * t) * (w b).1 x := by
    intro b t x
    simp only [w]
    have e : uu t * (dd (s b) (hs b))⁻¹ = (dd (s b) (hs b))⁻¹ * uu ((s b) ^ 2 * t) := by
      rw [mul_inv_eq_iff_eq_mul, mul_assoc, ← dd_uu, inv_mul_cancel_left]
    rw [mul_assoc, e, ← mul_assoc]
    refine (hPe a φ _ _).trans ?_
    rw [← mul_assoc, hsb]
  have hli : LinearIndependent ℝ w := by
    rw [Fintype.linearIndependent_iff]
    intro c hc b₀
    obtain ⟨x, hx⟩ : ∃ x, (w b₀).1 x ≠ 0 := by
      by_contra h
      push Not at h
      exact hw0 b₀ (Subtype.ext (funext h))
    have hc' : ∀ y, ∑ b, c b * (w b).1 y = 0 := by
      intro y
      have := congrFun (congrArg Subtype.val hc) y
      simpa using this
    have h3 : ∑ t, ψ (b₀ * t) * ∑ b, c b * (w b).1 (x * uu t) = 0 := by
      simp [hc']
    have h4 : ∑ t, ψ (b₀ * t) * ∑ b, c b * (w b).1 (x * uu t) =
        ∑ b, c b * (w b).1 x * ∑ t, ψ (t * (b₀ + b)) := by
      simp_rw [Finset.mul_sum, hwe]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun t _ => ?_
      rw [mul_add, hadd, mul_comm t, mul_comm t]; ring
    rw [h4] at h3
    simp_rw [hsum] at h3
    rw [Finset.sum_eq_single b₀] at h3
    · rw [CharTwo.add_self_eq_zero] at h3
      simp only [ite_true, mul_eq_zero, hq, hx, or_false] at h3
      exact h3
    · intro b _ hb
      rw [ite_eq_right, mul_zero]
      intro h
      apply hb
      apply Subtype.ext
      rw [← CharTwo.add_eq_zero]; rw [add_comm]; exact h
    · simp
  have := hli.fintype_card_le_finrank
  rwa [Fintype.card_subtype_compl, Fintype.card_subtype_eq] at this

end Quasi

section Classes

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]

/-- Trace. -/
def tr2 (g : SL2 F) : F := g.1 0 0 + g.1 1 1

/-- `M_s = (0 1; 1 s)`. -/
def Ms (s : F) : SL2 F := mk2 0 1 1 s (by
  linear_combination -(CharTwo.two_eq_zero : (2 : F) = 0))

lemma exists_sqrt (a : F) : ∃ b : F, b ^ 2 = a := by
  obtain ⟨s, hs⟩ := FiniteField.isSquare_of_char_two (ringChar.eq F 2) a
  exact ⟨s, by rw [hs, sq]⟩

lemma sl2_det' (g : SL2 F) : g.1 0 0 * g.1 1 1 + g.1 0 1 * g.1 1 0 = 1 := by
  have := sl2_det g; rwa [CharTwo.sub_eq_add] at this

/-- Lemma C.18 (normal form): every `g ≠ 1` is conjugate in `SL₂(F)` to `M_{tr g}`. -/
lemma conj_normal_form (g : SL2 F) (hg : g ≠ 1) : ∃ h : SL2 F, g * h = h * Ms (tr2 g) := by
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  have hdet := sl2_det' g
  -- a vector `(x, y)` with `(v, g v)` a basis
  obtain ⟨x, y, hxy⟩ : ∃ x y : F, x * (g.1 1 0 * x + g.1 1 1 * y) +
      (g.1 0 0 * x + g.1 0 1 * y) * y ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have c := hcon 1 0
    have b := hcon 0 1
    have s := hcon 1 1
    simp at c b
    rw [c, b] at s hdet
    simp only [mul_one, one_mul, zero_add, add_zero, mul_zero] at s hdet
    have had : g.1 0 0 = g.1 1 1 := by
      have : g.1 1 1 + g.1 0 0 = 0 := by linear_combination s
      rw [add_comm] at this
      exact (CharTwo.add_eq_zero).1 this
    have h1 : g.1 1 1 = 1 := by
      rw [had] at hdet
      have : (g.1 1 1 + 1) ^ 2 = 0 := by linear_combination hdet + (g.1 1 1 + 1) * h2
      exact (CharTwo.add_eq_zero).1 (pow_eq_zero_iff (two_ne_zero)|>.1 this)
    exact hg (sl2_ext (by simp [had, h1]) (by simp [b]) (by simp [c]) (by simp [h1]))
  set δ := x * (g.1 1 0 * x + g.1 1 1 * y) + (g.1 0 0 * x + g.1 0 1 * y) * y
  obtain ⟨μ, hμ⟩ := exists_sqrt δ
  have hμ0 : μ ≠ 0 := by rintro rfl; simp at hμ; exact hxy hμ.symm
  refine ⟨mk2 (μ⁻¹ * x) (μ⁻¹ * (g.1 0 0 * x + g.1 0 1 * y))
      (μ⁻¹ * y) (μ⁻¹ * (g.1 1 0 * x + g.1 1 1 * y)) ?_, ?_⟩
  · rw [CharTwo.sub_eq_add]
    have : μ⁻¹ * x * (μ⁻¹ * (g.1 1 0 * x + g.1 1 1 * y)) +
        μ⁻¹ * (g.1 0 0 * x + g.1 0 1 * y) * (μ⁻¹ * y) = μ⁻¹ ^ 2 * δ := by simp only [δ]; ring
    rw [this, ← hμ]; field_simp
  · apply sl2_ext <;> simp only [mul_val, Ms, tr2, mk2_00, mk2_01, mk2_10, mk2_11]
    · ring
    · linear_combination (-(μ⁻¹ * x)) * hdet + (μ⁻¹ * x * g.1 0 1 * g.1 1 0 - μ⁻¹ * x) * h2
    · ring
    · linear_combination (-(μ⁻¹ * y)) * hdet + (μ⁻¹ * y * g.1 0 1 * g.1 1 0 - μ⁻¹ * y) * h2

/-- Two nontrivial elements with the same trace are conjugate. -/
lemma conj_of_tr {g g' : SL2 F} (hg : g ≠ 1) (hg' : g' ≠ 1) (h : tr2 g = tr2 g') :
    ∃ k : SL2 F, k * g * k⁻¹ = g' := by
  obtain ⟨a, ha⟩ := conj_normal_form g hg
  obtain ⟨b, hb⟩ := conj_normal_form g' hg'
  refine ⟨b * a⁻¹, ?_⟩
  have e1 : a⁻¹ * g * a = Ms (tr2 g) := by rw [mul_assoc, ha, inv_mul_cancel_left]
  have e2 : g' = b * Ms (tr2 g') * b⁻¹ := by rw [← hb, mul_inv_cancel_right]
  rw [e2, ← h, ← e1]; group

/-- Lemma C.19 (squares of classes), first claim: if `K` is the conjugacy class of `d ≠ 1`,
every element of nonzero trace is a product of two elements of `K`. -/
lemma class_mul_class {d : SL2 F} (hd : d ≠ 1) {g : SL2 F} (hg : tr2 g ≠ 0) :
    ∃ k₁ k₂ : SL2 F, (k₁ * d * k₁⁻¹) * (k₂ * d * k₂⁻¹) = g := by
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  set τ := tr2 d
  obtain ⟨a, ha⟩ := exists_sqrt (tr2 g + τ ^ 2)
  set c := 1 + a ^ 2 + τ * a with hc
  have hXd : a * (a + τ) - 1 * c = 1 := by
    rw [CharTwo.sub_eq_add]; linear_combination (a ^ 2 + τ * a) * h2
  let X : SL2 F := mk2 a 1 c (a + τ) hXd
  have hM : Ms τ ≠ 1 := by
    intro h
    have := congrArg (fun g : SL2 F => g.1 0 1) h
    exact one_ne_zero (α := F) this
  have hX : X ≠ 1 := by
    intro h
    have := congrArg (fun g : SL2 F => g.1 0 1) h
    exact one_ne_zero (α := F) this
  obtain ⟨k₁, hk₁⟩ := conj_of_tr hd hM (by
    change τ = 0 + τ; ring)
  obtain ⟨k₂, hk₂⟩ := conj_of_tr hd hX (by
    change τ = a + (a + τ); linear_combination -a * h2)
  have htr : tr2 (Ms τ * X) = tr2 g := by
    simp only [tr2, mul_val, Ms, X, mk2_00, mk2_01, mk2_10, mk2_11, hc]
    simp only [tr2] at ha
    linear_combination ha + (1 + τ * a + τ ^ 2) * h2
  have hne : ∀ g : SL2 F, tr2 g ≠ 0 → g ≠ 1 := by
    rintro g h rfl
    apply h; simp only [tr2]; simp; linear_combination h2
  obtain ⟨k, hk⟩ := conj_of_tr (hne _ (htr ▸ hg)) (hne _ hg) htr
  refine ⟨k * k₁, k * k₂, ?_⟩
  rw [← hk, ← hk₁, ← hk₂]; group

/-- Lemma C.19, count: at least half of the elements of `SL₂(F_q)` have nonzero trace. -/
lemma card_tr_ne_zero (hq : 4 ≤ Fintype.card F) :
    (Fintype.card (SL2 F) : ℝ) / 2 ≤ ((univ.filter (fun g : SL2 F => tr2 g ≠ 0)).card : ℝ) := by
  have h0 : (univ.filter (fun g : SL2 F => tr2 g = 0)).card ≤ Fintype.card F ^ 2 := by
    have : Fintype.card F ^ 2 = (univ : Finset (F × F)).card := by simp [sq]
    rw [this]
    refine Finset.card_le_card_of_injOn (fun g => (g.1 0 1, g.1 1 0)) (by simp) ?_
    intro g hg h hh heq
    replace hg := (Finset.mem_filter.1 (Finset.mem_coe.1 hg)).2
    replace hh := (Finset.mem_filter.1 (Finset.mem_coe.1 hh)).2
    simp only [Prod.mk.injEq] at heq
    have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
    have eg := (CharTwo.add_eq_zero).1 (show g.1 0 0 + g.1 1 1 = 0 from hg)
    have eh := (CharTwo.add_eq_zero).1 (show h.1 0 0 + h.1 1 1 = 0 from hh)
    have dg := sl2_det' g
    have dh := sl2_det' h
    have : (g.1 1 1 + h.1 1 1) ^ 2 = 0 := by
      rw [eg, heq.1, heq.2] at dg
      rw [eh] at dh
      linear_combination dg - dh + (g.1 1 1 * h.1 1 1 + h.1 1 1 ^ 2) * h2
    have h11 := (CharTwo.add_eq_zero).1 (pow_eq_zero_iff (two_ne_zero)|>.1 this)
    exact sl2_ext (by rw [eg, eh, h11]) heq.1 heq.2 h11
  have htot := Finset.card_filter_add_card_filter_not (s := (univ : Finset (SL2 F)))
    (fun g => tr2 g = 0)
  rw [Finset.card_univ, card_SL2] at htot
  rw [card_SL2]
  set q := Fintype.card F
  have hq3 : q ≤ q ^ 3 := Nat.le_self_pow (by norm_num) _
  zify [hq3] at htot h0
  have hq' : (4 : ℝ) ≤ q := by exact_mod_cast hq
  have t : ((univ.filter (fun g : SL2 F => tr2 g = 0)).card : ℝ) +
    ((univ.filter (fun g : SL2 F => ¬ tr2 g = 0)).card : ℝ) = (q : ℝ) ^ 3 - q := by exact_mod_cast htot
  have t0 : ((univ.filter (fun g : SL2 F => tr2 g = 0)).card : ℝ) ≤ (q : ℝ) ^ 2 := by
    exact_mod_cast h0
  rw [Nat.cast_sub hq3]; push_cast
  nlinarith [mul_nonneg (sub_nonneg.2 hq') (sq_nonneg (q : ℝ))]

end Classes

end Explicit

end Cnmc
