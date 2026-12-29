/-
# The encoder and the decoder of the explicit code as algorithms (paper Definition 4.2)

`explicitDec` is the decoder of Definition 4.2, step by step:

1. if `γ₁` or `γ₂` does not begin with the bit `1`, output `⊥`;
2. compute `x = ι⁻¹(γ₁)` and `y = ι⁻¹(γ₂)`, and if `γ₃ ≠ ι(xy)`, output `⊥`;
3. compute `z = Ext(γ₁, γ₂)`, and output the last `k` bits of `z` if its first `19k` bits are
   zero, and `⊥` otherwise (`readMsg`).

Here `ι⁻¹(a ‖ c ‖ s)` is the matrix with columns `v = (a, c)ᵀ` and `w₀(v) + s v` (`iotaInv`).
`explicitEnc samp μ` is the encoder: sample a pair `(γ₁, γ₂)` with the sampler `samp` of Theorem
2.8(iii) on input `0^{19k} ‖ μ`, and output `(γ₁, γ₂, ι(ι⁻¹(γ₁) · ι⁻¹(γ₂)))`.

`code_algorithmic` (Lemma C.23): a code whose decoder accepts exactly the points of `ℒ_𝔾 ∩ 𝒦`
that `Ext` maps to `0^{19k} ‖ μ`, and whose encoder is uniform on `Γ_μ = Dec⁻¹(μ)`, has the
decoder `explicitDec` and the encoder `explicitEnc samp`, if `samp` outputs uniform pre-images.
-/
import CnmcLean.Explicit.Reduction
import CnmcLean.Explicit.Encoder

open Finset

namespace Cnmc

namespace Explicit

variable {F : Type} [Field F] [DecidableEq F] {e : ℕ}

/-- `ι⁻¹(a ‖ c ‖ s)`: the matrix with columns `v = (a, c)ᵀ` and `w₀(v) + s v` (Definition 4.1,
Lemma C.9(a)). Its determinant is `1` whenever `v ≠ 0` and `F` has characteristic `2`; the value
`1` in the other case is never used. -/
def iotaInv (eF : Bits e ≃ F) (g : Bits (3 * e)) : SL2 F :=
  let a : F := eF (fun i => g ⟨i.val, by omega⟩)
  let c : F := eF (fun i => g ⟨e + i.val, by omega⟩)
  let s : F := eF (fun i => g ⟨e + (e + i.val), by omega⟩)
  let w : F × F := w0 (a, c) + s • (a, c)
  if h : a * w.2 - w.1 * c = 1 then mk2 a w.1 c w.2 h else 1

/-- The decoder of Definition 4.2, as an algorithm (steps 1-3 of the header). -/
def explicitDec {k : ℕ} (eF : Bits e ≃ F) (Ext : Bits (3 * e) → Bits (3 * e) → Bits (19 * k + k))
    (γ : Fin 3 → Bits (3 * e)) : Option (Bits k) :=
  if FirstOne (γ 0) ∧ FirstOne (γ 1) then
    if γ 2 = iota eF (iotaInv eF (γ 0) * iotaInv eF (γ 1)) then readMsg (Ext (γ 0) (γ 1))
    else none
  else none

/-- The encoder of Definition 4.2, as an algorithm: the sampler `samp` of Theorem 2.8(iii) on
input `0^{19k} ‖ μ`, followed by `γ₃ = ι(ι⁻¹(γ₁) · ι⁻¹(γ₂))`. -/
noncomputable def explicitEnc {k : ℕ} (eF : Bits e ≃ F)
    (samp : Bits (19 * k + k) → PMF (Bits (3 * e) × Bits (3 * e))) (μ : Bits k) :
    PMF (Fin 3 → Bits (3 * e)) :=
  (samp (target μ)).map fun p => ![p.1, p.2, iota eF (iotaInv eF p.1 * iotaInv eF p.2)]

variable [CharP F 2] {eF : Bits e ≃ F}

/-- `ι⁻¹ ∘ ι` is the identity. -/
lemma iotaInv_iota (x : SL2 F) : iotaInv eF (iota eF x) = x := by
  have hd := sl2_det x
  have hc := coord_spec x
  have e1 : (eF fun i : Fin e => iota eF x ⟨i.val, by omega⟩) = x.1 0 0 := by
    simp [iota, cat3]
  have e2 : (eF fun i : Fin e => iota eF x ⟨e + i.val, by omega⟩) = x.1 1 0 := by
    simp [iota, cat3]
  have e3 : (eF fun i : Fin e => iota eF x ⟨e + (e + i.val), by omega⟩) = coord x := by
    simp only [iota, cat3]
    rw [← Equiv.apply_symm_apply eF (coord x)]
    congr 1
    funext i
    rw [dif_neg (by omega), dif_neg (by omega)]
    rw [Equiv.symm_apply_apply]
    exact congrArg _ (Fin.ext (by simp))
  have hw : w0 (x.1 0 0, x.1 1 0) + coord x • (x.1 0 0, x.1 1 0) = (x.1 0 1, x.1 1 1) := hc.symm
  unfold iotaInv
  simp only [e1, e2, e3, hw]
  rw [dif_pos hd]
  exact sl2_ext rfl rfl rfl rfl

/-- On `Σ°`, `ι⁻¹` inverts `ι`. -/
lemma iota_iotaInv [Fintype F] (he : 0 < e) (hF : XorAdd eF) {g : Bits (3 * e)} (hg : FirstOne g) :
    iota eF (iotaInv eF g) = g := by
  obtain ⟨x, -, rfl⟩ := Finset.mem_image.1
    (SigOne_subset he hF (Finset.mem_filter.2 ⟨Finset.mem_univ _, hg⟩))
  rw [iotaInv_iota]

/-- What the decoder accepts. -/
lemma explicitDec_some [Fintype F] {k : ℕ} (he : 0 < e) (hF : XorAdd eF)
    (Ext : Bits (3 * e) → Bits (3 * e) → Bits (19 * k + k)) (γ : Fin 3 → Bits (3 * e))
    (μ : Bits k) :
    explicitDec eF Ext γ = some μ ↔
      (∃ x y : SL2 F, γ = ![iota eF x, iota eF y, iota eF (x * y)]) ∧
        FirstOne (γ 0) ∧ FirstOne (γ 1) ∧ Ext (γ 0) (γ 1) = target μ := by
  unfold explicitDec
  constructor
  · intro h
    split_ifs at h with h1 h2
    refine ⟨⟨iotaInv eF (γ 0), iotaInv eF (γ 1), ?_⟩, h1.1, h1.2, (readMsg_eq _ _).1 h⟩
    funext i
    fin_cases i
    · exact (iota_iotaInv he hF h1.1).symm
    · exact (iota_iotaInv he hF h1.2).symm
    · exact h2
  · rintro ⟨⟨x, y, rfl⟩, h0, h1, hE⟩
    rw [if_pos ⟨h0, h1⟩]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, iotaInv_iota, if_true]
    exact (readMsg_eq _ _).2 hE

omit [CharP F 2] in
/-- `(u₁, u₂) ↦ (u₁, u₂, ι(ι⁻¹(u₁) · ι⁻¹(u₂)))` is injective. -/
lemma encLast_injective :
    Function.Injective fun p : Bits (3 * e) × Bits (3 * e) =>
      (![p.1, p.2, iota eF (iotaInv eF p.1 * iotaInv eF p.2)] : Fin 3 → Bits (3 * e)) :=
  fun _ _ h => Prod.ext (congrFun h 0) (congrFun h 1)

/-- **Lemma C.23 for the algorithms.** Let `C` be a code whose decoder accepts exactly the points of
`ℒ_𝔾 ∩ 𝒦` that `Ext` maps to `0^{19k} ‖ μ`, and whose encoder outputs a uniform element of
`Γ_μ = Dec⁻¹(μ)`. If `samp w` is uniform on the pairs of Theorem 2.8(ii), then `Dec` is the
algorithm `explicitDec` and `Enc` is the algorithm `explicitEnc samp`. -/
theorem code_algorithmic [Fintype F] {k : ℕ} (he : 0 < e) (hF : XorAdd eF)
    (Ext : Bits (3 * e) → Bits (3 * e) → Bits (19 * k + k))
    (samp : Bits (19 * k + k) → PMF (Bits (3 * e) × Bits (3 * e)))
    (hsamp : ∀ μ : Bits k, ∃ h, samp (target μ) = Paper.unif (onePre Ext (target μ)) h)
    (C : Paper.Code (fun _ : Fin 3 => Bits (3 * e)) (Bits k))
    (hdec : ∀ γ μ, C.Dec γ = some μ ↔
      (∃ x y : SL2 F, γ = ![iota eF x, iota eF y, iota eF (x * y)]) ∧
        FirstOne (γ 0) ∧ FirstOne (γ 1) ∧ Ext (γ 0) (γ 1) = target μ)
    (henc : ∀ μ, ∃ (Γμ : Finset (Paper.Word fun _ : Fin 3 => Bits (3 * e))) (h : Γμ.Nonempty),
      (∀ γ, γ ∈ Γμ ↔ C.Dec γ = some μ) ∧ C.Enc μ = Paper.unif Γμ h) :
    C.Dec = explicitDec eF Ext ∧ ∀ μ, C.Enc μ = explicitEnc eF samp μ := by
  classical
  have hD : C.Dec = explicitDec eF Ext := by
    funext γ
    refine Option.ext fun μ => ?_
    rw [hdec, explicitDec_some he hF]
  refine ⟨hD, fun μ => ?_⟩
  obtain ⟨Γμ, hΓ, hmem, hE⟩ := henc μ
  obtain ⟨hne, hs⟩ := hsamp μ
  rw [hE, explicitEnc, hs]
  refine (unif_map _ encLast_injective _ hne _ hΓ ?_).symm
  ext γ
  rw [hmem, hD, explicitDec_some he hF, Finset.mem_image]
  constructor
  · rintro ⟨⟨u1, u2⟩, hp, rfl⟩
    obtain ⟨-, h1, h2, h3⟩ := Finset.mem_filter.1 hp
    refine ⟨⟨iotaInv eF u1, iotaInv eF u2, ?_⟩, h1, h2, h3⟩
    funext i
    fin_cases i
    · exact (iota_iotaInv he hF h1).symm
    · exact (iota_iotaInv he hF h2).symm
    · rfl
  · rintro ⟨⟨x, y, rfl⟩, h1, h2, h3⟩
    refine ⟨(iota eF x, iota eF y), Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, h2, h3⟩, ?_⟩
    simp only [iotaInv_iota]

omit [CharP F 2] in
/-- If the code's encoder is defined on the message `1^k`, then some output of `Ext` ends with the
bit `1` (the last bit of `0^{19k} ‖ 1^k`). This is what the sampler for the hash needs. -/
lemma lastOne_of_code {k : ℕ} (hk : 1 ≤ k)
    (Ext : Bits (3 * e) → Bits (3 * e) → Bits (19 * k + k))
    (C : Paper.Code (fun _ : Fin 3 => Bits (3 * e)) (Bits k))
    (hdec : ∀ γ μ, C.Dec γ = some μ ↔
      (∃ x y : SL2 F, γ = ![iota eF x, iota eF y, iota eF (x * y)]) ∧
        FirstOne (γ 0) ∧ FirstOne (γ 1) ∧ Ext (γ 0) (γ 1) = target μ)
    (henc : ∀ μ, ∃ (Γμ : Finset (Paper.Word fun _ : Fin 3 => Bits (3 * e))) (h : Γμ.Nonempty),
      (∀ γ, γ ∈ Γμ ↔ C.Dec γ = some μ) ∧ C.Enc μ = Paper.unif Γμ h) :
    ∃ x y : Bits (3 * e), ∀ h : 0 < 19 * k + k,
      Ext x y ⟨19 * k + k - 1, by omega⟩ = true := by
  obtain ⟨Γμ, ⟨γ, hγ⟩, hmem, -⟩ := henc fun _ => true
  obtain ⟨-, -, -, hE⟩ := (hdec γ _).1 ((hmem γ).1 hγ)
  refine ⟨γ 0, γ 1, fun _ => ?_⟩
  rw [hE, show (⟨19 * k + k - 1, by omega⟩ : Fin (19 * k + k)) =
    Fin.natAdd (19 * k) ⟨k - 1, by omega⟩ from Fin.ext (by simp; omega)]
  rw [target, Fin.append_right]

end Explicit

end Cnmc
