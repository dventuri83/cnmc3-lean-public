/-
# The encoder is exact (Lemma C.23, without the running times)
-/
import CnmcLean.Explicit.GroupStrings

open Finset

namespace Cnmc

namespace Explicit

/-- The set of pairs in property (ii) of Theorem 2.8: the pre-images `(x, y)` of `z` such that both
strings begin with `1`. -/
def onePre {n l : ℕ} (Ext : Bits n → Bits n → Bits l) (z : Bits l) : Finset (Bits n × Bits n) :=
  univ.filter (fun p => FirstOne p.1 ∧ FirstOne p.2 ∧ Ext p.1 p.2 = z)

/-- Property (ii) of Theorem 2.8: every `z` has exactly `2^{2n-ℓ-2}` such pre-images. -/
def OneBalanced {n l : ℕ} (Ext : Bits n → Bits n → Bits l) : Prop :=
  ∀ z, (onePre Ext z).card * 2 ^ (l + 2) = 2 ^ (2 * n)

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {e k : ℕ}

/-- `(u₁, u₂) ↦ (u₁, u₂, ι(ι⁻¹(u₁) · ι⁻¹(u₂)))`. -/
noncomputable def complete (eF : Bits e ≃ F) (p : Bits (3 * e) × Bits (3 * e)) :
    Word 3 (Bits (3 * e)) :=
  ![p.1, p.2, iota eF (Function.invFun (iota eF) p.1 * Function.invFun (iota eF) p.2)]

/-- The code `Π[ℒ_𝔾 ∩ 𝒦, Ext]`. -/
def explicitCode (eF : Bits e ≃ F) (Ext : Bits (3 * e) → Bits (3 * e) → Bits (19 * k + k)) :
    Decoder 3 (Bits (3 * e)) (Bits k) :=
  piCode (table (iota eF) ∩ box (Kbox eF)) Ext

variable {eF : Bits e ≃ F} {Ext : Bits (3 * e) → Bits (3 * e) → Bits (19 * k + k)}

lemma complete_injective : Function.Injective (complete eF) := fun _ _ h =>
  Prod.ext (congrFun h 0) (congrFun h 1)

/-- `γ ↦ (γ₁, γ₂)` is a bijection from `Γ_μ` onto `𝒫_μ`, with inverse `complete`. -/
lemma image_onePre [CharP F 2] (he : 0 < e) (hF : XorAdd eF) (m : Bits k) :
    (onePre Ext (target m)).image (complete eF) = (explicitCode eF Ext).cls m := by
  ext u
  have hinv := Function.leftInverse_invFun (iota_injective (eF := eF))
  rw [Decoder.mem_cls]
  change _ ↔ piDec _ Ext u = some m
  rw [piDec_eq, Finset.mem_inter]
  constructor
  · intro hu
    obtain ⟨⟨x, y⟩, hp, rfl⟩ := Finset.mem_image.1 hu
    obtain ⟨-, hx, hy, hE⟩ := Finset.mem_filter.1 hp
    have hx' : x ∈ SigOne (3 * e) := Finset.mem_filter.2 ⟨Finset.mem_univ _, hx⟩
    have hy' : y ∈ SigOne (3 * e) := Finset.mem_filter.2 ⟨Finset.mem_univ _, hy⟩
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 (SigOne_subset he hF hx')
    obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 (SigOne_subset he hF hy')
    refine ⟨⟨mem_table.2 ⟨a, b, ?_⟩, Fintype.mem_piFinset.2 fun i => ?_⟩, hE⟩
    · simp only [complete, hinv a, hinv b]
    · fin_cases i
      · exact hx'
      · exact hy'
      · exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  · rintro ⟨⟨ht, hK⟩, hE⟩
    obtain ⟨a, b, rfl⟩ := mem_table.1 ht
    have hK := Fintype.mem_piFinset.1 hK
    refine Finset.mem_image.2 ⟨(iota eF a, iota eF b), Finset.mem_filter.2 ⟨Finset.mem_univ _,
      (Finset.mem_filter.1 (hK 0)).2, (Finset.mem_filter.1 (hK 1)).2, hE⟩, ?_⟩
    simp only [complete, hinv a, hinv b]

/-- Lemma C.23(a): `|Γ_μ| = 2^{2n-20k-2}`. -/
theorem card_cls_explicit [CharP F 2] (he : 0 < e) (hF : XorAdd eF) (hbal : OneBalanced Ext)
    (m : Bits k) : ((explicitCode eF Ext).cls m).card * 2 ^ (20 * k + 2) = 2 ^ (2 * (3 * e)) := by
  rw [← image_onePre he hF, Finset.card_image_of_injective _ complete_injective, ← hbal (target m)]
  congr 2; ring

/-- The image of the uniform distribution under an injective map. -/
lemma unif_map {α β : Type} [DecidableEq β] (f : α → β) (hf : Function.Injective f) (Y : Finset α)
    (h : Y.Nonempty) (Z : Finset β) (hZ : Z.Nonempty) (hYZ : Y.image f = Z) :
    (Paper.unif Y h).map f = Paper.unif Z hZ := by
  classical
  subst hYZ
  ext b
  rw [PMF.map_apply, Paper.unif_apply, Finset.card_image_of_injective _ hf]
  by_cases hb : b ∈ Y.image f
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
    rw [ite_eq_left hb, tsum_eq_single a]
    · rw [ite_eq_left rfl, Paper.unif_apply, ite_eq_left ha]
    · intro a' ha'
      exact ite_eq_right fun h => ha' (hf h).symm
  · rw [ite_eq_right hb]
    refine ENNReal.tsum_eq_zero.2 fun a => ?_
    split_ifs with h1
    · rw [Paper.unif_apply, ite_eq_right]
      exact fun ha => hb (Finset.mem_image.2 ⟨a, ha, h1.symm⟩)
    · rfl

/-- Lemma C.23(c): sample a uniformly random pair `(u₁, u₂)` with `Ext(u₁, u₂) = 0^{19k} ‖ μ` such
that both strings begin with `1`, and output `(u₁, u₂, ι(ι⁻¹(u₁) · ι⁻¹(u₂)))`. The output is
uniformly distributed on `Γ_μ`, i.e. it has the distribution `Enc(μ)`. -/
theorem encoder_exact [CharP F 2] (he : 0 < e) (hF : XorAdd eF)
    (h : ∀ m, ((explicitCode eF Ext).cls m).Nonempty) (m : Bits k)
    (h' : (onePre Ext (target m)).Nonempty) :
    (Paper.unif (onePre Ext (target m)) h').map (complete eF) =
      ((explicitCode eF Ext).code h).Enc m :=
  unif_map _ complete_injective _ h' _ (h m) (image_onePre he hF m)

end Explicit

end Cnmc
