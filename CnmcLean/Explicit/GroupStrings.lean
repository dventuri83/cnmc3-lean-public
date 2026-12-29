/-
# Group elements as strings (Definition 4.1 and Lemma C.9)

An element of a field `F` with `2^e` elements is a string of `e` bits. The strings are given by a
bijection `eF : {0,1}^e ≃ F` that maps the bitwise xor to the sum (`XorAdd eF`). The coordinates in
the polynomial basis, which the paper uses, are an example, and `XorAdd` implies that the string of
zeros is the element `0`.
-/
import CnmcLean.Explicit.SL2
import CnmcLean.Explicit.RegularTable

open Finset

namespace Cnmc

namespace Explicit

/-! ### Strings -/

lemma card_bits (m : ℕ) : Fintype.card (Bits m) = 2 ^ m := by simp [Bits]

/-- The string `x` begins with the bit `1`. -/
def FirstOne {n : ℕ} (x : Bits n) : Prop := ∀ h : 0 < n, x ⟨0, h⟩ = true

instance {n : ℕ} (x : Bits n) : Decidable (FirstOne x) := by unfold FirstOne; infer_instance

/-- `Σ°`: the strings that begin with `1`. -/
def SigOne (n : ℕ) : Finset (Bits n) := univ.filter FirstOne

/-- `|Σ°| = m/2`. -/
lemma card_SigOne {n : ℕ} (hn : 0 < n) : (SigOne n).card * 2 = 2 ^ n := by
  let flip : Bits n → Bits n := fun x => Function.update x ⟨0, hn⟩ (!x ⟨0, hn⟩)
  have hff : ∀ x, flip (flip x) = x := fun x => by
    simp only [flip, Function.update_self, Function.update_idem, Bool.not_not,
      Function.update_eq_self]
  have h1 : (SigOne n).card = (univ.filter fun x : Bits n => ¬ FirstOne x).card := by
    refine Finset.card_bij' (fun x _ => flip x) (fun x _ => flip x) ?_ ?_ (fun x _ => hff x)
      (fun x _ => hff x)
    · intro x hx
      have := (Finset.mem_filter.1 hx).2 hn
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun h => ?_⟩
      have := h hn
      simp_all [flip]
    · intro x hx
      have := (Finset.mem_filter.1 hx).2
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun h => ?_⟩
      have h0 : x ⟨0, hn⟩ = false := by
        by_contra h'
        exact this fun _ => by simpa using h'
      simp [flip, h0]
  have h2 := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Bits n))) FirstOne
  rw [Finset.card_univ, card_bits] at h2
  unfold SigOne at h1 ⊢
  omega

/-- The bijection `e` maps the bitwise xor to the sum: `e⁻¹` gives the coordinates in some
`𝔽₂`-basis. -/
def XorAdd {a : ℕ} {L : Type} [Add L] (e : Bits a ≃ L) : Prop :=
  ∀ u v : Bits a, e (fun i => xor (u i) (v i)) = e u + e v

lemma XorAdd.zero {a : ℕ} {L : Type} [AddGroup L] {e : Bits a ≃ L} (h : XorAdd e) :
    e (fun _ => false) = 0 := by
  have := h (fun _ => false) (fun _ => false)
  simpa using this

/-- A field whose elements are strings with the bitwise xor as sum has characteristic `2`. -/
lemma XorAdd.charP {a : ℕ} {L : Type} [Field L] {e : Bits a ≃ L} (h : XorAdd e) : CharP L 2 := by
  have h1 := h (e.symm 1) (e.symm 1)
  simp only [Bool.xor_self, Equiv.apply_symm_apply] at h1
  rw [h.zero] at h1
  exact CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero (by rw [← one_add_one_eq_two]; exact h1.symm)

/-- `a ‖ c ‖ s`. -/
def cat3 {e : ℕ} (a c s : Bits e) : Bits (3 * e) := fun i =>
  if h1 : i.val < e then a ⟨i.val, h1⟩
  else if h2 : i.val - e < e then c ⟨i.val - e, h2⟩
  else s ⟨i.val - e - e, by have := i.isLt; omega⟩

lemma cat3_injective {e : ℕ} {a c s a' c' s' : Bits e} (h : cat3 a c s = cat3 a' c' s') :
    a = a' ∧ c = c' ∧ s = s' := by
  refine ⟨funext fun i => ?_, funext fun i => ?_, funext fun i => ?_⟩
  · have hi := i.isLt
    have := congrFun h ⟨i.val, by omega⟩
    simpa [cat3] using this
  · have hi := i.isLt
    have := congrFun h ⟨e + i.val, by omega⟩
    simpa [cat3] using this
  · have hi := i.isLt
    have := congrFun h ⟨e + (e + i.val), by omega⟩
    simpa [cat3] using this

lemma cat3_surjective {e : ℕ} (x : Bits (3 * e)) : ∃ a c s : Bits e, cat3 a c s = x := by
  refine ⟨fun i => x ⟨i.val, by omega⟩, fun i => x ⟨e + i.val, by omega⟩,
    fun i => x ⟨e + (e + i.val), by omega⟩, funext fun i => ?_⟩
  have hi := i.isLt
  unfold cat3
  split_ifs with h1 h2
  · rfl
  · simp only; congr 1; ext; simp only; omega
  · simp only; congr 1; ext; simp only; omega

/-! ### The map `ι` -/

section

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- The first column of a matrix of determinant `1`; it is nonzero. -/
def col (g : SL2 F) : {v : F × F // v ≠ 0} :=
  ⟨(g.1 0 0, g.1 1 0), fun h => by
    have := sl2_det g
    simp only [Prod.mk_eq_zero] at h
    rw [h.1, h.2] at this; simp at this⟩

/-- The element `s` with `(b, d)ᵀ = w₀(v) + s v`, where `w₀(v) = (0, a⁻¹)ᵀ` if `a ≠ 0` and
`w₀(v) = (c⁻¹, 0)ᵀ` if `a = 0`; see `coord_spec`. -/
def coord (g : SL2 F) : F := if g.1 0 0 = 0 then g.1 1 1 / g.1 1 0 else g.1 0 1 / g.1 0 0

/-- `w₀(v)`. -/
def w0 (v : F × F) : F × F := if v.1 = 0 then (v.2⁻¹, 0) else (0, v.1⁻¹)

variable [CharP F 2]

omit [Fintype F] in
/-- Lemma C.9(a): the second column of `g` is `w₀(v) + s v`. -/
lemma coord_spec (g : SL2 F) :
    (g.1 0 1, g.1 1 1) = w0 (col g).1 + coord g • (col g).1 := by
  have hd := sl2_det g
  have h2 : ∀ x : F, -x = x := fun x => CharTwo.neg_eq x
  simp only [col, coord, w0]
  by_cases h : g.1 0 0 = 0
  · have hc : g.1 1 0 ≠ 0 := by rintro hc; rw [h, hc] at hd; simp at hd
    simp only [h, ite_true, Prod.smul_mk, smul_eq_mul, mul_zero, Prod.mk_add_mk, add_zero, zero_add]
    rw [h, zero_mul, zero_sub, h2] at hd
    refine Prod.ext ?_ ?_
    · simp only; field_simp; exact hd
    · simp only; field_simp
  · simp only [h, ite_false, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, zero_add]
    refine Prod.ext ?_ ?_
    · simp only; field_simp
    · simp only; field_simp; linear_combination hd

omit [Fintype F] in
/-- `g ↦ (v, s)` is a bijection from `SL₂(F)` onto `(F² ∖ {0}) × F`. -/
lemma col_coord_bij : Function.Bijective (fun g : SL2 F => (col g, coord g)) := by
  constructor
  · intro g g' h
    simp only [Prod.mk.injEq] at h
    have e := coord_spec g
    rw [h.1, h.2, ← coord_spec g'] at e
    have e1 := congrArg Subtype.val h.1
    simp only [col, Prod.mk.injEq] at e1 e
    exact sl2_ext e1.1 e.1 e1.2 e.2
  · rintro ⟨⟨⟨a, c⟩, hv⟩, s⟩
    have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
    by_cases ha : a = 0
    · subst ha
      have hc : c ≠ 0 := by rintro rfl; exact hv rfl
      refine ⟨mk2 0 c⁻¹ c (s * c) (by field_simp; linear_combination -h2), ?_⟩
      refine Prod.ext (Subtype.ext rfl) ?_
      simp only [coord, mk2_00, mk2_10, mk2_11, ite_true]
      field_simp
    · refine ⟨mk2 a (s * a) c (a⁻¹ + s * c) (by field_simp; ring), ?_⟩
      refine Prod.ext (Subtype.ext rfl) ?_
      simp only [coord, mk2_00, mk2_01, ha, ite_false]
      field_simp

/-- Definition 4.1: `ι(x) = a ‖ c ‖ s`, where `(a, c)` is the first column `v` of `x`, and where the
second column of `x` is `w₀(v) + s v` (`coord_spec`). -/
def iota {e : ℕ} (eF : Bits e ≃ F) (x : SL2 F) : Bits (3 * e) :=
  cat3 (eF.symm (x.1 0 0)) (eF.symm (x.1 1 0)) (eF.symm (coord x))

variable {e : ℕ} {eF : Bits e ≃ F}

omit [Fintype F] in
/-- Lemma C.9(a): `ι` is injective. -/
lemma iota_injective : Function.Injective (iota eF) := by
  intro x y h
  obtain ⟨h1, h2, h3⟩ := cat3_injective h
  have h1 := eF.symm.injective h1
  have h2 := eF.symm.injective h2
  have h3 := eF.symm.injective h3
  exact col_coord_bij.1 (Prod.ext (Subtype.ext (Prod.ext h1 h2)) h3)

/-- Lemma C.9(a): the image `Σ̂` of `ι` consists of the strings `a ‖ c ‖ s` with
`(a, c) ≠ (0, 0)`. -/
lemma mem_image_iota (a c s : Bits e) :
    cat3 a c s ∈ univ.image (iota eF) ↔ (eF a, eF c) ≠ 0 := by
  constructor
  · intro h
    obtain ⟨x, -, hx⟩ := Finset.mem_image.1 h
    obtain ⟨h1, h2, -⟩ := cat3_injective hx
    rw [← h1, ← h2, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact (col x).2
  · intro h
    obtain ⟨x, hx⟩ := col_coord_bij.2 (⟨(eF a, eF c), h⟩, eF s)
    refine Finset.mem_image.2 ⟨x, Finset.mem_univ _, ?_⟩
    have h1 := congrArg (fun z => z.1.1.1) hx
    have h2 := congrArg (fun z => z.1.1.2) hx
    have h3 := congrArg Prod.snd hx
    simp only [col] at h1 h2 h3
    unfold iota
    rw [h1, h2, h3]
    simp

/-- Lemma C.9(a): `Σ° ⊆ Σ̂`. -/
lemma SigOne_subset (he : 0 < e) (hF : XorAdd eF) : SigOne (3 * e) ⊆ univ.image (iota eF) := by
  intro x hx
  obtain ⟨a, c, s, rfl⟩ := cat3_surjective x
  refine (mem_image_iota a c s).2 fun h => ?_
  have h1 : eF a = eF fun _ => false := (congrArg Prod.fst h).trans hF.zero.symm
  have h2 := (Finset.mem_filter.1 hx).2 (by omega)
  rw [eF.injective h1] at h2
  simp [cat3, he] at h2

/-- Definition 4.1: the box `𝒦 = Σ° × Σ° × Σ̂`. -/
def Kbox (eF : Bits e ≃ F) : Fin 3 → Finset (Bits (3 * e)) :=
  ![SigOne (3 * e), SigOne (3 * e), univ.image (iota eF)]

lemma Kbox_subset (he : 0 < e) (hF : XorAdd eF) (i : Fin 3) :
    Kbox eF i ⊆ univ.image (iota eF) := by
  fin_cases i
  · exact SigOne_subset he hF
  · exact SigOne_subset he hF
  · exact Finset.Subset.refl _

end

/-- Lemma C.9(b): the multiplication table of a group is a partial Latin square. -/
lemma table_latin {Q H : Type*} [Fintype Q] [DecidableEq Q] [Group H] [Fintype H] [DecidableEq H]
    {ι : H → Q} (hι : Function.Injective ι) : IsLatin (table ι) := by
  intro u hu v hv i j hij h1 h2
  obtain ⟨a, b, rfl⟩ := mem_table.1 hu
  obtain ⟨a', b', rfl⟩ := mem_table.1 hv
  have key : a = a' ∧ b = b' := by
    fin_cases i <;> fin_cases j <;> simp at hij h1 h2
    · exact ⟨hι h1, hι h2⟩
    · have := hι h1; have h3 := hι h2; subst this; exact ⟨rfl, mul_left_cancel h3⟩
    · exact ⟨hι h2, hι h1⟩
    · have := hι h1; have h3 := hι h2; subst this; exact ⟨mul_right_cancel h3, rfl⟩
    · have := hι h2; have h3 := hι h1; subst this; exact ⟨rfl, mul_left_cancel h3⟩
    · have := hι h2; have h3 := hι h1; subst this; exact ⟨mul_right_cancel h3, rfl⟩
  rw [key.1, key.2]

end Explicit

end Cnmc
