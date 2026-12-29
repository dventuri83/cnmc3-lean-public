/-
# Small facts of the paper: Theorem C.21, Proposition A.3(i), the rate (Section 6)

* `theorem_C_21`: Theorem C.21 for `SL₂(𝔽)` with the bound on `n` of the paper, instead of the four
  inequalities that `few_rich` assumes.
* `proposition_A_3_i_simulator`: Proposition A.3(i), with the simulator given explicitly.
* `rate_le`: a 3-state code has rate at most `2/3`.
-/
import CnmcLean.Explicit.Main
import CnmcLean.PaperTheorems

open Finset

namespace Cnmc

namespace Explicit

section

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]

/-- **Theorem C.21** (few points in rich cells). Let `𝔾 = SL₂(𝔽)` with `|𝔽| = 2^e`, let `n = 3e` and
`m = 2^n`, let `ℒ = {(ι(x), ι(y), ι(xy))}`, let `η ∈ (0, 1/12]`, and let `cT ≥ 1` be a constant for
which (T1) holds. If `n ≥ max{20/η, 100 log₂(cT)/η}`, then for every `ℒ' ⊆ ℒ` and every triple `φ` of
partial functions the rich cells contain in total at most `m^{2-c}` points of `ℒ'`, where
`c = η/(100 cT)`. -/
theorem theorem_C_21 {cT : ℝ} (hcT : 1 ≤ cT) (hT1 : TaoBSG.{0} cT) {η : ℝ} (hη : 0 < η)
    (hη' : η ≤ 1 / 12) {e : ℕ} (eF : Bits e ≃ F)
    (hn1 : 20 / η ≤ ((3 * e : ℕ) : ℝ)) (hn2 : 100 * Real.logb 2 cT / η ≤ ((3 * e : ℕ) : ℝ))
    {L : Finset (Word 3 (Bits (3 * e)))} (hL : L ⊆ table (iota eF))
    (φ : Fin 3 → Bits (3 * e) → Option (Bits (3 * e))) :
    (Rich L φ η : ℝ) ≤ ((2 : ℝ) ^ (3 * e)) ^ (2 - η / (100 * cT)) := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = 3 * e := ⟨_, rfl⟩
  rw [← hn] at hn1 hn2
  have hcT0 : 0 < cT := by linarith
  obtain ⟨c, hc⟩ : ∃ c, c = η / (100 * cT) := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; positivity
  have hCc : cT * c = η / 100 := by rw [hc]; field_simp
  have hcη : c ≤ η / 100 := by rw [← hCc]; nlinarith
  have h20 : 20 ≤ η * n := by rwa [div_le_iff₀ hη, mul_comm] at hn1
  have hlog : 100 * Real.logb 2 cT ≤ η * n := by rwa [div_le_iff₀ hη, mul_comm (n : ℝ)] at hn2
  have hn240 : (240 : ℝ) ≤ n := by nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hn3' : (n : ℝ) = 3 * e := by rw [hn]; push_cast; rfl
  have he3 : 3 ≤ e := by
    have : (3 : ℝ) ≤ e := by linarith
    exact_mod_cast this
  -- the field and the group
  have hFc : Fintype.card F = 2 ^ e := by rw [← Fintype.card_congr eF, card_bits]
  have hq : (Fintype.card F : ℝ) = P2 e := by rw [hFc, P2_nat]; push_cast; rfl
  have hq8 : 8 ≤ Fintype.card F := by
    rw [hFc]; exact (by norm_num : 8 = 2 ^ 3).le.trans (Nat.pow_le_pow_right (by norm_num) he3)
  have hq8' : (8 : ℝ) ≤ P2 e := by rw [← hq]; exact_mod_cast hq8
  have hν : (2 : ℝ) ^ n = P2 e ^ 3 := by rw [← P2_nat, P2_pow, hn3']; congr 1; push_cast; ring
  have hG : (Fintype.card (SL2 F) : ℝ) = P2 e ^ 3 - P2 e := by
    rw [card_SL2, Nat.cast_sub (Nat.le_self_pow (by norm_num) _), Nat.cast_pow, hq]
  have hGν2 : (2 : ℝ) ^ n / 2 ≤ Fintype.card (SL2 F) := by
    rw [hG, hν]; nlinarith [mul_self_nonneg (P2 e), mul_pos (P2_pos e) (P2_pos e)]
  have hD : ((2 : ℝ) ^ n) ^ (1 / 3 : ℝ) / 2 ≤ ((Fintype.card F - 1 : ℕ) : ℝ) := by
    have e1 : ((2 : ℝ) ^ n) ^ (1 / 3 : ℝ) = P2 e := by rw [nu_rpow, hn3']; congr 1; ring
    rw [e1, Nat.cast_sub (by omega), hq]; push_cast; linarith
  have hquasi := sl2_quasirandom (F := F)
  subst hn
  have hQ : Fintype.card (Bits (3 * e)) = 2 ^ (3 * e) := card_bits _
  have e2 : (2 : ℝ) = P2 1 := by simp [P2]
  rw [← hc]
  refine few_rich (D := Fintype.card F - 1) (c := c) (c' := c + 3 * cT * c)
    iota_injective hcT hT1 (by omega) hquasi (sl2_classes (by omega))
    (ν := (2 : ℝ) ^ (3 * e)) (by rw [hQ]; push_cast; rfl)
    (by rw [← P2_nat]; exact Real.one_lt_rpow (by norm_num) (by linarith)) hGν2 hD hη
    hc rfl ?_ ?_ ?_ ?_ hL φ
  · rw [nu_rpow, hCc]
    calc cT = P2 (Real.logb 2 cT) := (Real.rpow_logb (by norm_num) (by norm_num) hcT0).symm
      _ ≤ _ := P2_mono (by nlinarith)
  · rw [nu_rpow]
    calc (2 : ℝ) = P2 1 := e2
      _ ≤ _ := P2_mono (by nlinarith)
  · rw [nu_rpow, nu_rpow]
    calc 2 * P2 (((3 * e : ℕ) : ℝ) * (8 / 3)) = P2 (1 + ((3 * e : ℕ) : ℝ) * (8 / 3)) := by
          rw [P2_add, ← e2]
      _ < _ := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by nlinarith)
  · rw [nu_rpow]
    have e4 : (4 : ℝ) = P2 2 := by rw [P2]; norm_num
    rw [e4]; exact P2_mono (by nlinarith)

/-- **Theorem C.21** without hypotheses: `cT = cTao = 2^1141`, for which `taoBSG` proves (T1). -/
theorem theorem_C_21_closed {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / 12) {e : ℕ} (eF : Bits e ≃ F)
    (hn1 : 20 / η ≤ ((3 * e : ℕ) : ℝ)) (hn2 : 100 * Real.logb 2 cTao / η ≤ ((3 * e : ℕ) : ℝ))
    {L : Finset (Word 3 (Bits (3 * e)))} (hL : L ⊆ table (iota eF))
    (φ : Fin 3 → Bits (3 * e) → Option (Bits (3 * e))) :
    (Rich L φ η : ℝ) ≤ ((2 : ℝ) ^ (3 * e)) ^ (2 - η / (100 * cTao)) :=
  theorem_C_21 one_le_cTao taoBSG hη hη' eF hn1 hn2 hL φ

end

end Explicit

end Cnmc

namespace Paper

variable {t : ℕ} {Sg : Fin t → Type} {M : Type}

/-- **Proposition A.3(i), with the simulator.** The simulator `oracleSimulator kind C μ*` works for
every `μ*`. Before the first round it runs `Enc(μ*)` once. In each round it runs `oracle`, which
evaluates the query on one point, and which runs `Dec` at most once (`oracle_uses_Dec_once`). -/
theorem proposition_A_3_i_simulator {kind : Kind} (hk : kind ≠ .weak) (C : Code Sg M) {q : ℕ}
    {ε : ℝ} (hε : 0 ≤ ε) (hsec : C.IsSecure kind q ε) (μs : M)
    (A : PMF (Algorithm (Tampering Sg) (Answer Sg M) Bool q)) (μ : M) :
    SD (withOracle kind C A μ) (withSimulator A (oracleSimulator kind C μs)) ≤ ε := by
  rw [withSimulator_oracleSimulator]
  by_cases hμ : μ = μs
  · rw [hμ, SD_self]; exact hε
  · have := hsec μ μs hμ fun _ _ => A
    rw [C.advantage_eq, Tamper_eq_withOracle hk, Tamper_eq_withOracle hk] at this
    simpa using this

/-- In each round the oracle, and thus also the simulator of Proposition A.3(i), uses `Dec` only
through its value on the single point `f(γ)`, where `f` is the query. -/
theorem oracle_uses_Dec_once (kind : Kind) (Dec Dec' : Word Sg → Option M) (μ₀ μ₁ : M) (γ : Word Sg)
    (s : Flag) (f : Tampering Sg) (h : Dec (f.apply γ) = Dec' (f.apply γ)) :
    oracle kind Dec μ₀ μ₁ γ s f = oracle kind Dec' μ₀ μ₁ γ s f := by
  cases s with
  | dead => rfl
  | alive => simp only [oracle, h]

/-- **The rate of a 3-state code is at most `2/3` (Section 6).** If a code with three states of `n`
bits and with messages of `k ≥ 1` bits is `(1 + 3n, ε)`-secure against the super-strong oracle, for
some `ε < 1`, then `k ≤ 2n`, i.e. the rate `k/(3n)` is at most `2/3`. -/
theorem rate_le {n k : ℕ} (hk : 1 ≤ k) (C : Code (fun _ : Fin 3 => Bits n) (Bits k)) {ε : ℝ}
    (hε : ε < 1) (hsec : C.IsSecure .superStrong (1 + 3 * n) ε) :
    k ≤ 2 * n ∧ (k : ℝ) / (3 * n) ≤ 2 / 3 := by
  classical
  have : Nontrivial (Bits k) := by
    refine Fintype.one_lt_card_iff_nontrivial.1 ?_
    rw [Cnmc.Explicit.card_bits]
    exact Nat.one_lt_two_pow (by omega)
  have hb : 1 + ∑ j, nbits (fun _ : Fin 3 => Bits n) j = 1 + 3 * n := by
    simp [nbits, Finset.sum_const]
  have h := (corollary_B_3_ii C hε (by rw [hb]; exact hsec)).2 0 1 (by decide)
  rw [Cnmc.Explicit.card_bits, ← pow_add] at h
  -- a codeword for every message
  have hx : ∀ μ : Bits k, ∃ γ, C.Dec γ = some μ := fun μ => by
    obtain ⟨γ, hγ⟩ := (C.Enc μ).support_nonempty
    exact ⟨γ, C.dec_of_mem_support hγ⟩
  choose g hg using hx
  have hv : ∀ μ, C.Valid (g μ) := fun μ => by unfold Code.Valid; rw [hg μ]; simp
  have h2 : Nat.card (Bits k) ≤ Nat.card {γ // C.Valid γ} :=
    Nat.card_le_card_of_injective (fun μ => ⟨g μ, hv μ⟩) fun μ μ' e => by
      have e' : g μ = g μ' := congrArg Subtype.val e
      have := hg μ
      rw [e', hg μ'] at this
      exact (Option.some.inj this).symm
  rw [Nat.card_eq_fintype_card, Cnmc.Explicit.card_bits] at h2
  have h3 : k ≤ n + n := (Nat.pow_le_pow_iff_right (by norm_num)).1 (h2.trans h)
  have hn : 0 < n := by omega
  refine ⟨by omega, ?_⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h4 : (k : ℝ) ≤ n + n := by exact_mod_cast h3
  rw [div_le_iff₀ (by positivity)]
  linarith

end Paper
