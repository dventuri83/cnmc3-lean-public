/-
The Balog–Szemerédi–Gowers theorem in the form `BSG₂` that lean-bourgain imported from
LeanAPAP (Y. Dillies, B. Mehta, Apache-2.0, https://github.com/YaelDillies/LeanAPAP,
file `LeanAPAP/Extras/BSG.lean`). The statement and the proof follow that file step by step;
the only change is that the convolutions `𝟭 A ○ 𝟭 B` and `𝟭 B ○ 𝟭 B`, which LeanAPAP defines
in a library that does not exist for our Mathlib version, are written out as the counting
functions `#(X A B s)` and `q B x` below.
-/
import Mathlib
import Pseudorandom.Compat

open Finset
open scoped Pointwise Combinatorics.Additive

namespace BSGPort

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- `X A B s = A ∩ (s + B)`, the set whose size is `(𝟭 A ○ 𝟭 B) s`. -/
def X (A B : Finset G) (s : G) : Finset G := A.filter fun a => a - s ∈ B

/-- `q B x = (𝟭 B ○ 𝟭 B) x`, the number of pairs `(c, d) ∈ B × B` with `c - d = x`. -/
def q (B : Finset G) (x : G) : ℕ := #((B ×ˢ B).filter fun p => p.1 - p.2 = x)

variable {A B : Finset G}

lemma X_subset (s : G) : X A B s ⊆ A := filter_subset _ _

lemma mem_X {s a : G} : a ∈ X A B s ↔ a ∈ A ∧ a - s ∈ B := mem_filter

lemma card_X_eq (s : G) : #(X A B s) = #((A ×ˢ B).filter fun p => p.1 - p.2 = s) := by
  refine card_bij (fun a _ => (a, a - s)) ?_ ?_ ?_
  · intro a ha
    rw [mem_X] at ha
    simp [ha]
  · intro a _ b _ h
    exact (Prod.mk.inj h).1
  · rintro ⟨a, b⟩ hp
    simp only [mem_filter, mem_product] at hp
    obtain ⟨⟨ha, hb⟩, rfl⟩ := hp
    exact ⟨a, mem_X.2 ⟨ha, by simpa using hb⟩, by simp⟩

lemma card_X_le (s : G) : #(X A B s) ≤ #B := by
  refine card_le_card_of_injOn (fun a => a - s) (fun a ha => (mem_X.1 ha).2) ?_
  intro a _ b _ h
  simpa using h

/-- `∑ s, (𝟭 A ○ 𝟭 B) s = |A| |B|`. -/
lemma sum_card_X : ∑ s, (#(X A B s) : ℝ) = #A * #B := by
  rw [← Nat.cast_sum, ← Nat.cast_mul, ← card_product]
  congr 1
  rw [card_eq_sum_card_fiberwise (f := fun p : G × G => p.1 - p.2) (t := univ)
    (fun _ _ => mem_univ _)]
  exact sum_congr rfl fun s _ => card_X_eq s

/-- `∑ s, (𝟭 A ○ 𝟭 B) s ^ 2 = E[A, B]`. -/
lemma sum_card_X_sq : ∑ s, (#(X A B s) : ℝ) ^ 2 = E[A, B] := by
  have h1 : ∀ s, #(X A B s) ^ 2 =
      #(((A ×ˢ B) ×ˢ (A ×ˢ B)).filter fun x => x.1.1 - x.1.2 = s ∧ x.2.1 - x.2.2 = s) := by
    intro s
    rw [sq, card_X_eq, ← card_product, ← filter_product]
  have h2 : ∑ s, #(X A B s) ^ 2 =
      #(((A ×ˢ B) ×ˢ (A ×ˢ B)).filter fun x => x.1.1 - x.1.2 = x.2.1 - x.2.2) := by
    rw [card_eq_sum_card_fiberwise (f := fun x : (G × G) × G × G => x.1.1 - x.1.2) (t := univ)
      (fun _ _ => mem_univ _)]
    refine sum_congr rfl fun s _ => ?_
    rw [h1, filter_filter]
    congr 1
    ext x
    simp only [mem_filter]
    constructor
    · rintro ⟨hx, h1, h2⟩
      exact ⟨hx, h1.trans h2.symm, h1⟩
    · rintro ⟨hx, h, h1⟩
      exact ⟨hx, h1, h.symm.trans h1⟩
  have h3 : ∑ s, (#(X A B s) : ℝ) ^ 2 = ((∑ s, #(X A B s) ^ 2 : ℕ) : ℝ) := by push_cast; rfl
  rw [h3, h2, Nat.cast_inj, addEnergy]
  refine card_bij (fun x _ => ((x.1.1, x.2.1), (x.2.2, x.1.2))) ?_ ?_ ?_
  · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ hx
    simp only [mem_filter, mem_product] at hx ⊢
    refine ⟨⟨⟨hx.1.1.1, hx.1.2.1⟩, hx.1.2.2, hx.1.1.2⟩, ?_⟩
    exact sub_eq_sub_iff_add_eq_add.1 hx.2
  · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ _ ⟨⟨a', b'⟩, ⟨c', d'⟩⟩ _ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := h
    rfl
  · rintro ⟨⟨a, c⟩, ⟨d, b⟩⟩ hx
    simp only [mem_filter, mem_product] at hx
    refine ⟨((a, b), (c, d)), ?_, rfl⟩
    simp only [mem_filter, mem_product]
    refine ⟨⟨⟨hx.1.1.1, hx.1.2.2⟩, hx.1.1.2, hx.1.2.1⟩, ?_⟩
    exact sub_eq_sub_iff_add_eq_add.2 hx.2

/-- Claim two of the LeanAPAP proof (Cauchy–Schwarz). -/
lemma claim_two :
    (E[A, B] : ℝ) ^ 2 / (#A * #B) ≤ ∑ s, (#(X A B s) : ℝ) * #(X A B s) ^ 2 := by
  have hCS := sum_mul_sq_le_sq_mul_sq univ (fun s => Real.sqrt (#(X A B s) : ℝ))
    (fun s => Real.sqrt (#(X A B s) : ℝ) * #(X A B s))
  have hsq : ∀ s, Real.sqrt (#(X A B s) : ℝ) ^ 2 = #(X A B s) := fun s =>
    Real.sq_sqrt (Nat.cast_nonneg _)
  simp only [mul_pow, hsq, ← mul_assoc, ← sq] at hCS
  rw [sum_card_X_sq, sum_card_X] at hCS
  rcases (Nat.cast_nonneg (α := ℝ) (#A * #B)).eq_or_lt with h | h
  · rw [← Nat.cast_mul, ← h, div_zero]
    exact sum_nonneg fun s _ => by positivity
  · push_cast at h
    rw [div_le_iff₀ h, mul_comm]
    exact hCS

lemma card_inter_eq_sum (s : G) {H : Finset (G × G)} (hH : H ⊆ A ×ˢ A) :
    #((X A B s ×ˢ X A B s) ∩ H) =
      ∑ p ∈ H, if p.1 - s ∈ B ∧ p.2 - s ∈ B then 1 else 0 := by
  rw [← card_filter, inter_comm, ← filter_mem_eq_inter]
  congr 1
  refine filter_congr fun p hp => ?_
  have := mem_product.1 (hH hp)
  simp only [mem_product, mem_X, this, true_and]

lemma sum_indicator_eq_q (a b : G) :
    ∑ s : G, (if a - s ∈ B ∧ b - s ∈ B then 1 else 0) = q B (a - b) := by
  rw [sum_boole, q]
  refine card_bij (fun s _ => (a - s, b - s)) ?_ ?_ ?_
  · intro s hs
    simp only [mem_filter, mem_univ, true_and] at hs
    simp [hs]
  · intro s _ t _ h
    simpa using (Prod.mk.inj h).1
  · rintro ⟨c, d⟩ hp
    simp only [mem_filter, mem_product] at hp
    refine ⟨a - c, ?_, ?_⟩
    · simp only [mem_filter, mem_univ, true_and]
      refine ⟨by simpa using hp.1.1, ?_⟩
      have : b - (a - c) = d := by
        calc b - (a - c) = c - (a - b) := by abel
          _ = c - (c - d) := by rw [← hp.2]
          _ = d := by abel
      rw [this]; exact hp.1.2
    · have : b - (a - c) = d := by
        calc b - (a - c) = c - (a - b) := by abel
          _ = c - (c - d) := by rw [← hp.2]
          _ = d := by abel
      simp [this]

/-- Claims three to five of the LeanAPAP proof. -/
lemma claim_five {H : Finset (G × G)} (hH : H ⊆ A ×ˢ A) :
    ∑ s, (#(X A B s) : ℝ) * #((X A B s ×ˢ X A B s) ∩ H) ≤
      #B * ∑ p ∈ H, (q B (p.1 - p.2) : ℝ) := by
  calc ∑ s, (#(X A B s) : ℝ) * #((X A B s ×ˢ X A B s) ∩ H)
      ≤ ∑ s, (#B : ℝ) * #((X A B s ×ˢ X A B s) ∩ H) := by
        refine sum_le_sum fun s _ => mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
        exact_mod_cast card_X_le s
    _ = #B * ∑ p ∈ H, (q B (p.1 - p.2) : ℝ) := by
        rw [← mul_sum]
        congr 1
        simp only [card_inter_eq_sum _ hH, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
          Nat.cast_zero]
        rw [sum_comm]
        refine sum_congr rfl fun p _ => ?_
        rw [← sum_indicator_eq_q p.1 p.2]
        push_cast
        rfl

/-- The pairs whose difference has few representations. -/
noncomputable def H_choice (A B : Finset G) (c : ℝ) : Finset (G × G) :=
  (A ×ˢ A).filter fun ab =>
    (q B (ab.1 - ab.2) : ℝ) ≤ c / 2 * ((E[A, B] : ℝ) ^ 2 / (#A ^ 3 * #B ^ 2))

lemma claim_six (c : ℝ) (hc : 0 ≤ c) :
    ∑ s, (#(X A B s) : ℝ) * #((X A B s ×ˢ X A B s) ∩ H_choice A B c) ≤
      c / 2 * ((E[A, B] : ℝ) ^ 2 / (#A * #B)) := by
  refine (claim_five (filter_subset _ _)).trans ?_
  have h1 : ∑ ab ∈ H_choice A B c, (q B (ab.1 - ab.2) : ℝ) ≤
      #(H_choice A B c) * (c / 2 * ((E[A, B] : ℝ) ^ 2 / (#A ^ 3 * #B ^ 2))) := by
    rw [← nsmul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun x hx => (mem_filter.1 hx).2
  have hA : (#(H_choice A B c) : ℝ) ≤ #A ^ 2 := by
    norm_cast
    exact (card_le_card (filter_subset _ _)).trans_eq (by simp [sq])
  refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans ?_
  rcases (#A).eq_zero_or_pos with hA0 | hA0
  · simp [hA0]
  rcases (#B).eq_zero_or_pos with hB0 | hB0
  · simp [hB0]
  have hA' : (0 : ℝ) < #A := by exact_mod_cast hA0
  have hB' : (0 : ℝ) < #B := by exact_mod_cast hB0
  calc (#B : ℝ) * (#(H_choice A B c) * (c / 2 * ((E[A, B] : ℝ) ^ 2 / (#A ^ 3 * #B ^ 2))))
      ≤ (#B : ℝ) * (#A ^ 2 * (c / 2 * ((E[A, B] : ℝ) ^ 2 / (#A ^ 3 * #B ^ 2)))) := by
        gcongr
    _ = c / 2 * ((E[A, B] : ℝ) ^ 2 / (#A * #B)) := by field_simp

lemma claim_seven (c : ℝ) (hc : 0 ≤ c) (hA : (0 : ℝ) < #A) (hB : (0 : ℝ) < #B) :
    ∑ s, (#(X A B s) : ℝ) *
        ((c / 2) * ((E[A, B] : ℝ) ^ 2 / (#A ^ 2 * #B ^ 2)) +
          #((X A B s ×ˢ X A B s) ∩ H_choice A B c)) ≤
      ∑ s, (#(X A B s) : ℝ) * (c * #(X A B s) ^ 2) := by
  calc _ = (c / 2 * ((E[A, B] : ℝ) ^ 2 / (#A * #B))) +
        ∑ s, (#(X A B s) : ℝ) * #((X A B s ×ˢ X A B s) ∩ H_choice A B c) := by
        rw [show (∑ s, (#(X A B s) : ℝ) * ((c / 2) * ((E[A, B] : ℝ) ^ 2 / (#A ^ 2 * #B ^ 2)) +
            #((X A B s ×ˢ X A B s) ∩ H_choice A B c))) =
            (c / 2) * ((E[A, B] : ℝ) ^ 2 / (#A ^ 2 * #B ^ 2)) * ∑ s, (#(X A B s) : ℝ) +
            ∑ s, (#(X A B s) : ℝ) * #((X A B s ×ˢ X A B s) ∩ H_choice A B c) by
          rw [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun s _ => by ring]
        rw [sum_card_X]
        congr 1
        field_simp
    _ ≤ c / 2 * ((E[A, B] : ℝ) ^ 2 / (#A * #B)) + c / 2 * ((E[A, B] : ℝ) ^ 2 / (#A * #B)) :=
        by linarith [claim_six (A := A) (B := B) c hc]
    _ = c * ((E[A, B] : ℝ) ^ 2 / (#A * #B)) := by ring
    _ ≤ c * ∑ s, (#(X A B s) : ℝ) * #(X A B s) ^ 2 := by gcongr; exact claim_two
    _ = _ := by rw [mul_sum]; exact sum_congr rfl fun s _ => by ring

lemma claim_eight (c : ℝ) (hc : 0 ≤ c) (hA : (0 : ℝ) < #A) (hB : (0 : ℝ) < #B) :
    ∃ s : G, ((c / 2) * ((E[A, B] : ℝ) ^ 2 / (#A ^ 2 * #B ^ 2)) +
          #((X A B s ×ˢ X A B s) ∩ H_choice A B c)) ≤ c * #(X A B s) ^ 2 := by
  by_contra! h
  refine (claim_seven c hc hA hB).not_gt ?_
  have hpos : ∃ i, (0 : ℝ) < #(X A B i) := by
    by_contra! h0
    have : ∑ s, (#(X A B s) : ℝ) ≤ 0 := sum_nonpos fun s _ => h0 s
    rw [sum_card_X] at this
    nlinarith
  obtain ⟨i, hi⟩ := hpos
  refine sum_lt_sum (fun s _ => mul_le_mul_of_nonneg_left (h s).le (Nat.cast_nonneg _)) ?_
  exact ⟨i, mem_univ _, mul_lt_mul_of_pos_left (h i) hi⟩

lemma lemma_one' {c K : ℝ} (hc : 0 < c) (hK : 0 < K)
    (hE : K⁻¹ * (#A ^ 2 * #B) ≤ E[A, B]) (hA : (0 : ℝ) < #A) (hB : (0 : ℝ) < #B) :
    ∃ s : G, #A / (2 * K) ≤ #(X A B s) ∧
      (1 - c) * #(X A B s) ^ 2 ≤
        #((X A B s ×ˢ X A B s).filter
          (fun ab => c / 2 * (K ^ 2)⁻¹ * #A ≤ (q B (ab.1 - ab.2) : ℝ))) := by
  obtain ⟨s, hs⟩ := claim_eight c hc.le hA hB
  set Xs := X A B s
  have hE' : (#A : ℝ) ^ 2 * #B / K ≤ E[A, B] := by rwa [inv_mul_eq_div] at hE
  have hEpos : (0 : ℝ) < E[A, B] := lt_of_lt_of_le (by positivity) hE'
  -- `E² / (A² B²) ≥ A² / K²`
  have hkey : (#A : ℝ) ^ 2 / K ^ 2 ≤ (E[A, B] : ℝ) ^ 2 / (#A ^ 2 * #B ^ 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h2 : ((#A : ℝ) ^ 2 * #B) ^ 2 ≤ ((E[A, B] : ℝ) * K) ^ 2 := by
      have : (#A : ℝ) ^ 2 * #B ≤ E[A, B] * K := by rwa [div_le_iff₀ hK] at hE'
      exact pow_le_pow_left₀ (by positivity) this 2
    nlinarith [h2]
  refine ⟨s, ?_, ?_⟩
  · have h1 : c / 2 * ((E[A, B] : ℝ) ^ 2 / (#A ^ 2 * #B ^ 2)) ≤ c * #Xs ^ 2 :=
      (le_add_of_nonneg_right (Nat.cast_nonneg _)).trans hs
    have h2 : (#A : ℝ) ^ 2 / K ^ 2 / 2 ≤ #Xs ^ 2 := by
      have := (mul_le_mul_of_nonneg_left hkey (by positivity : (0 : ℝ) ≤ c / 2)).trans h1
      nlinarith
    have h3 : (#A / (2 * K)) ^ 2 ≤ (#Xs : ℝ) ^ 2 := by
      refine le_trans ?_ h2
      rw [div_pow, mul_pow]
      rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg (#A : ℝ), sq_nonneg K]
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).1 h3
  · rw [one_sub_mul, sub_le_comm]
    refine ((le_add_of_nonneg_left (by positivity)).trans hs).trans' ?_
    rw [sq, ← Nat.cast_mul, ← card_product, ← cast_card_sdiff (filter_subset _ _),
      ← filter_not]
    refine Nat.cast_le.2 (card_le_card ?_)
    rintro ⟨a, b⟩ hab
    simp only [mem_filter, not_le] at hab
    refine mem_inter.2 ⟨hab.1, ?_⟩
    simp only [H_choice, mem_filter]
    refine ⟨mem_product.2 ((mem_product.1 hab.1).imp (X_subset s ·) (X_subset s ·)),
      hab.2.le.trans ?_⟩
    rw [mul_assoc]
    gcongr
    calc (K ^ 2)⁻¹ * (#A : ℝ) = (#A ^ 2 / K ^ 2) / #A := by field_simp
      _ ≤ ((E[A, B] : ℝ) ^ 2 / (#A ^ 2 * #B ^ 2)) / #A := by gcongr
      _ = (E[A, B] : ℝ) ^ 2 / (#A ^ 3 * #B ^ 2) := by field_simp

/-! ### Lemma 2 -/

lemma many_pairs {K : ℝ} {x : G}
    (hab : (1 / 8 : ℝ) / 2 * (K ^ 2)⁻¹ * #A ≤ q B x) :
    #A / (2 ^ 4 * K ^ 2) ≤ (q B x : ℝ) :=
  calc _ = (1 / 8 : ℝ) / 2 * (K ^ 2)⁻¹ * #A := by ring
       _ ≤ q B x := hab

/-- `A'` in the LeanAPAP proof. -/
noncomputable def oneOfPair (H : Finset (G × G)) (X : Finset G) : Finset G :=
  X.filter fun x => (3 / 4 : ℝ) * #X ≤ #(H.filter fun yz => yz.1 = x)

variable {H : Finset (G × G)} {Y : Finset G} {x : G}

lemma oneOfPair_mem :
    x ∈ oneOfPair H Y ↔ x ∈ Y ∧ (3 / 4 : ℝ) * #Y ≤ #(H.filter fun yz => yz.1 = x) :=
  mem_filter

lemma oneOfPair_mem' (hH : H ⊆ Y ×ˢ Y) :
    #(H.filter fun yz => yz.1 = x) = #(Y.filter fun c => (x, c) ∈ H) := by
  refine card_bij (fun y _ => y.2) ?_ ?_ ?_
  · rintro ⟨a, b⟩ hab
    simp only [mem_filter] at hab ⊢
    obtain ⟨hab, rfl⟩ := hab
    exact ⟨(mem_product.1 (hH hab)).2, hab⟩
  · rintro ⟨a, b⟩ h1 ⟨a', b'⟩ h2 h
    simp only [mem_filter] at h1 h2
    simp only at h
    rw [h1.2, h2.2, h]
  · intro b hb
    simp only [mem_filter] at hb
    exact ⟨(x, b), by simp [hb.2], rfl⟩

lemma oneOfPair_bound_one :
    ∑ x ∈ Y \ oneOfPair H Y, (#(H.filter (fun xy => xy.1 = x)) : ℝ) ≤
      (3 / 4 : ℝ) * #Y ^ 2 :=
  calc _ ≤ ∑ _x ∈ Y \ oneOfPair H Y, (3 / 4 : ℝ) * #Y := sum_le_sum fun i hi => by
          simp only [mem_sdiff, oneOfPair_mem, not_and, not_le] at hi
          exact (hi.2 hi.1).le
       _ = #(Y \ oneOfPair H Y) * ((3 / 4 : ℝ) * #Y) := by simp
       _ ≤ #Y * ((3 / 4 : ℝ) * #Y) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.2 (card_le_card sdiff_subset)) (by positivity)
       _ = _ := by ring

lemma oneOfPair_bound_two (hH : H ⊆ Y ×ˢ Y) (Hcard : (7 / 8 : ℝ) * #Y ^ 2 ≤ #H) :
    (1 / 8 : ℝ) * #Y ^ 2 ≤ #Y * #(oneOfPair H Y) := by
  have hsub : oneOfPair H Y ⊆ Y := filter_subset _ _
  have hfib : (#H : ℝ) = ∑ x ∈ Y, (#(H.filter (fun xy => xy.1 = x)) : ℝ) := by
    rw [← Nat.cast_sum, card_eq_sum_card_fiberwise (f := fun p : G × G => p.1)
      (fun p hp => (mem_product.1 (hH hp)).1)]
  have hsplit : ∑ x ∈ Y, (#(H.filter (fun xy => xy.1 = x)) : ℝ) =
      ∑ x ∈ Y \ oneOfPair H Y, (#(H.filter (fun xy => xy.1 = x)) : ℝ) +
        ∑ x ∈ oneOfPair H Y, (#(H.filter (fun xy => xy.1 = x)) : ℝ) :=
    (sum_sdiff hsub).symm
  have hbig : ∑ x ∈ oneOfPair H Y, (#(H.filter (fun xy => xy.1 = x)) : ℝ) ≤
      ∑ _x ∈ oneOfPair H Y, (#Y : ℝ) := sum_le_sum fun i _ => Nat.cast_le.2 <| by
    rw [oneOfPair_mem' hH]
    exact card_le_card (filter_subset _ _)
  rw [sum_const, nsmul_eq_mul] at hbig
  have := oneOfPair_bound_one (H := H) (Y := Y)
  nlinarith

lemma oneOfPair_bound {K : ℝ} (hH : H ⊆ Y ×ˢ Y) (hX : (0 : ℝ) < #Y)
    (Hcard : (7 / 8 : ℝ) * #Y ^ 2 ≤ #H) (h : #A / (2 * K) ≤ #Y) :
    #A / (2 ^ 4 * K) ≤ #(oneOfPair H Y) :=
  calc _ = (#A / (2 * K)) / 8 := by ring
       _ ≤ (#Y / 8 : ℝ) := by gcongr
       _ ≤ #(oneOfPair H Y) :=
            le_of_mul_le_mul_left ((oneOfPair_bound_two hH Hcard).trans_eq' (by ring)) hX

lemma quadruple_bound_right {a b : G} (H : Finset (G × G)) (Y : Finset G) (h : x = a - b) :
    (#((Y.filter fun c => (a, c) ∈ H ∧ (b, c) ∈ H).sigma fun c =>
      ((B ×ˢ B) ×ˢ B ×ˢ B).filter fun z : (G × G) × G × G =>
        z.1.1 - z.1.2 = a - c ∧ z.2.1 - z.2.2 = b - c) : ℝ) ≤
      #(((B ×ˢ B) ×ˢ B ×ˢ B).filter fun z : (G × G) × G × G =>
        (z.1.1 - z.1.2) - (z.2.1 - z.2.2) = x) := by
  rw [h, Nat.cast_le]
  refine card_le_card_of_injOn Sigma.snd ?_ ?_
  · rintro ⟨c, z⟩ hz
    simp only [mem_coe, mem_sigma, mem_filter] at hz ⊢
    refine ⟨hz.2.1, ?_⟩
    rw [hz.2.2.1, hz.2.2.2]
    abel
  · rintro ⟨c, z⟩ hz ⟨c', z'⟩ hz' (h : z = z')
    subst h
    simp only [mem_coe, mem_sigma, mem_filter] at hz hz'
    have : c = c' := by
      have h1 := hz.2.2.1
      have h2 := hz'.2.2.1
      have := h1.symm.trans h2
      simpa using this
    subst this
    rfl

lemma quadruple_bound_c {a b : G} (ha : a ∈ oneOfPair H Y)
    (hb : b ∈ oneOfPair H Y) (hH : H ⊆ Y ×ˢ Y) :
    (#Y : ℝ) / 2 ≤ #(Y.filter fun c => (a, c) ∈ H ∧ (b, c) ∈ H) := by
  rw [oneOfPair_mem, oneOfPair_mem' hH] at ha hb
  rw [filter_and, cast_card_inter, ← filter_or]
  have : (#(Y.filter fun c => (a, c) ∈ H ∨ (b, c) ∈ H) : ℝ) ≤ #Y := by
    rw [Nat.cast_le]
    exact card_le_card (filter_subset _ _)
  linarith [ha.2, hb.2, this]

lemma quadruple_bound_other {a b c : G} {K : ℝ}
    (hac : (a, c) ∈ H) (hbc : (b, c) ∈ H)
    (hH : ∀ x ∈ H, (1 / 8 : ℝ) / 2 * (K ^ 2)⁻¹ * #A ≤ q B (x.1 - x.2)) :
    (#A / (2 ^ 4 * K ^ 2)) ^ 2 ≤ (#(((B ×ˢ B) ×ˢ B ×ˢ B).filter fun z : (G × G) × G × G =>
        z.1.1 - z.1.2 = a - c ∧ z.2.1 - z.2.2 = b - c) : ℝ) := by
  rw [filter_product (s := B ×ˢ B) (t := B ×ˢ B) (fun z => z.1 - z.2 = a - c)
    (fun z => z.1 - z.2 = b - c), card_product, sq, Nat.cast_mul]
  have h1 := many_pairs (hH _ hac)
  have h2 := many_pairs (hH _ hbc)
  exact mul_le_mul h1 h2 (by positivity) (Nat.cast_nonneg _)

lemma quadruple_bound_left {a b : G} {K : ℝ}
    (ha : a ∈ oneOfPair H Y) (hb : b ∈ oneOfPair H Y)
    (hH : ∀ x ∈ H, (1 / 8 : ℝ) / 2 * (K ^ 2)⁻¹ * #A ≤ q B (x.1 - x.2))
    (hH' : H ⊆ Y ×ˢ Y) :
    ((#Y : ℝ) / 2) * (#A / (2 ^ 4 * K ^ 2)) ^ 2 ≤
      #((Y.filter fun c => (a, c) ∈ H ∧ (b, c) ∈ H).sigma fun c =>
      ((B ×ˢ B) ×ˢ B ×ˢ B).filter fun z : (G × G) × G × G =>
        z.1.1 - z.1.2 = a - c ∧ z.2.1 - z.2.2 = b - c) :=
  calc _ ≤ ∑ _x ∈ Y.filter fun c => (a, c) ∈ H ∧ (b, c) ∈ H,
            ((#A / (2 ^ 4 * K ^ 2)) ^ 2 : ℝ) := by
                rw [sum_const, nsmul_eq_mul]
                gcongr ?_ * _
                exact quadruple_bound_c ha hb hH'
       _ ≤ ∑ c ∈ Y.filter fun c => (a, c) ∈ H ∧ (b, c) ∈ H,
            (#(((B ×ˢ B) ×ˢ B ×ˢ B).filter fun z : (G × G) × G × G =>
                z.1.1 - z.1.2 = a - c ∧ z.2.1 - z.2.2 = b - c) : ℝ) := sum_le_sum fun i hi => by
            simp only [mem_filter] at hi
            exact quadruple_bound_other hi.2.1 hi.2.2 hH
       _ = _ := by rw [card_sigma, Nat.cast_sum]

lemma quadruple_bound {K : ℝ} (hx : x ∈ oneOfPair H Y - oneOfPair H Y)
    (hH : ∀ x ∈ H, (1 / 8 : ℝ) / 2 * (K ^ 2)⁻¹ * #A ≤ q B (x.1 - x.2))
    (hH' : H ⊆ Y ×ˢ Y) :
    (#A ^ 2 * #Y) / (2 ^ 9 * K ^ 4) ≤
      (#(((B ×ˢ B) ×ˢ B ×ˢ B).filter fun z : (G × G) × G × G =>
        (z.1.1 - z.1.2) - (z.2.1 - z.2.2) = x) : ℝ) := by
  rw [mem_sub] at hx
  obtain ⟨a, ha, b, hb, rfl⟩ := hx
  refine (quadruple_bound_right H Y rfl).trans' ?_
  refine (quadruple_bound_left ha hb hH hH').trans_eq' ?_
  ring

lemma big_quadruple_bound {K : ℝ}
    (hH : ∀ x ∈ H, (1 / 8 : ℝ) / 2 * (K ^ 2)⁻¹ * #A ≤ q B (x.1 - x.2))
    (hH' : H ⊆ Y ×ˢ Y) (hX : #A / (2 * K) ≤ #Y) :
    (#(oneOfPair H Y - oneOfPair H Y) : ℝ) * (#A ^ 3 / (2 ^ 10 * K ^ 5)) ≤ #B ^ 4 :=
  calc _ = (#(oneOfPair H Y - oneOfPair H Y) : ℝ) *
                ((#A ^ 2 * (#A / (2 * K))) / (2 ^ 9 * K ^ 4)) := by ring
       _ ≤ (#(oneOfPair H Y - oneOfPair H Y) : ℝ) * ((#A ^ 2 * #Y) / (2 ^ 9 * K ^ 4)) := by
          gcongr
       _ = ∑ _x ∈ oneOfPair H Y - oneOfPair H Y, ((#A ^ 2 * #Y) / (2 ^ 9 * K ^ 4) : ℝ) := by
          simp
       _ ≤ ∑ x ∈ oneOfPair H Y - oneOfPair H Y,
          (#(((B ×ˢ B) ×ˢ B ×ˢ B).filter fun z : (G × G) × G × G =>
            (z.1.1 - z.1.2) - (z.2.1 - z.2.2) = x) : ℝ) :=
              sum_le_sum fun x hx => quadruple_bound hx hH hH'
       _ ≤ ∑ x, (#(((B ×ˢ B) ×ˢ B ×ˢ B).filter fun z : (G × G) × G × G =>
            (z.1.1 - z.1.2) - (z.2.1 - z.2.2) = x) : ℝ) :=
              sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by positivity)
       _ = _ := by
          rw [← Nat.cast_sum, ← card_eq_sum_card_fiberwise (fun _ _ => mem_univ _)]
          simp only [card_product, Nat.cast_mul]
          ring

theorem BSG_aux {K : ℝ} (hK : 0 < K) (hA : (0 : ℝ) < #A) (hB : (0 : ℝ) < #B)
    (hAB : K⁻¹ * (#A ^ 2 * #B) ≤ E[A, B]) :
    ∃ s : G, ∃ A' ⊆ X A B s, (2 ^ 4 : ℝ)⁻¹ * K⁻¹ * #A ≤ #A' ∧
    (#(A' - A') : ℝ) ≤ 2 ^ 10 * K ^ 5 * #B ^ 4 / #A ^ 3 := by
  obtain ⟨s, hX₂, hX₃⟩ := lemma_one' (c := 1 / 8) (by norm_num) hK hAB hA hB
  set Y := X A B s
  set H : Finset (G × G) := (Y ×ˢ Y).filter
    fun ab => (1 / 8 : ℝ) / 2 * (K ^ 2)⁻¹ * #A ≤ q B (ab.1 - ab.2)
  have hY : (0 : ℝ) < #Y := hX₂.trans_lt' (by positivity)
  refine ⟨s, oneOfPair H Y, filter_subset _ _, ?_, ?_⟩
  · rw [← mul_inv, inv_mul_eq_div]
    exact oneOfPair_bound (filter_subset _ _) hY (hX₃.trans_eq' (by norm_num)) hX₂
  have := big_quadruple_bound (H := H) (fun x hx => (mem_filter.1 hx).2) (filter_subset _ _) hX₂
  rw [le_div_iff₀ (by positivity)]
  rw [mul_div_assoc', div_le_iff₀ (by positivity)] at this
  exact this.trans_eq (by ring)

theorem BSG₂ {K : ℝ} (hK : 0 ≤ K) (hB : B.Nonempty) (hAB : K⁻¹ * (#A ^ 2 * #B) ≤ E[A, B]) :
    ∃ A' ⊆ A, ∃ B' ⊆ B, (2 ^ 4 : ℝ)⁻¹ * K⁻¹ * #A ≤ #A' ∧
    (2 ^ 4 : ℝ)⁻¹ * K⁻¹ * #A ≤ #B' ∧
      (#(A' - B') : ℝ) ≤ 2 ^ 10 * K ^ 5 * #B ^ 4 / #A ^ 3 := by
  obtain rfl | hA := A.eq_empty_or_nonempty
  · exact ⟨∅, by simp, ∅, by simp⟩
  obtain rfl | hK := eq_or_lt_of_le hK
  · exact ⟨∅, by simp, ∅, by simp⟩
  obtain ⟨s, A', hA', h1, h2⟩ := BSG_aux hK (by simpa [card_pos]) (by simpa [card_pos]) hAB
  have hinj : Set.InjOn (fun a : G => a - s) A' := fun a _ b _ h => by simpa using h
  refine ⟨A', hA'.trans (X_subset s), A'.image (fun a => a - s), ?_, h1, ?_, ?_⟩
  · intro b hb
    obtain ⟨a, ha, rfl⟩ := mem_image.1 hb
    exact (mem_X.1 (hA' ha)).2
  · rwa [card_image_of_injOn hinj]
  · have : A' - A'.image (fun a => a - s) = (A' - A').image (fun z => z + s) := by
      ext z
      simp only [mem_sub, mem_image]
      constructor
      · rintro ⟨a, ha, _, ⟨b, hb, rfl⟩, rfl⟩
        exact ⟨a - b, ⟨a, ha, b, hb, rfl⟩, by abel⟩
      · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
        exact ⟨a, ha, b - s, ⟨b, hb, rfl⟩, by abel⟩
    rw [this, card_image_of_injective _ (add_left_injective s)]
    exact h2

end BSGPort
