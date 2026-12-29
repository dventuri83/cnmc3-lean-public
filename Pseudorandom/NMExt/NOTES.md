# The non-malleable extractor of Chattopadhyay 2016, Section 11.2 (11.2.12 to 11.2.20)

Source: E. Chattopadhyay, PhD thesis (The University of Texas at Austin, 2016), Chapter 11.2 (full version of
Chattopadhyay-Zuckerman 2014). Why this is the part needed for [Li23, Lemma 5.1]: Li23's Lemma 4.2
appends distinct advice strings to every source, so every tampering function is free of fixed
points. Theorem 11.2.20 (some tampering function has no fixed point) is then enough, and
Theorem 11.2.21 and the non-malleability of `snmExt` (thesis Theorem 11.2.8, from Li12b) are not
needed. In Theorem 11.2.20 `snmExt` is used only as a strong two-source extractor; we use the inner
product over `F_p^2` with output reduced mod `M` instead.

| File | Content | Thesis |
|---|---|---|
| Enc.lean | `E x = x^4+x^2+x`, `Φ`, `card_not_unit_le`, `not_subspace_a/b`, `encoded_growth` | Claims 11.2.12 to 11.2.14, Lemma 11.2.13 with Thm 11.2.10 |
| Friendly.lean | `PolyBd`, `PF`, `TF`, `FH`, `plus_friendly`, `decomposition` | Lemmas 11.2.16, 11.2.18 |
| Collision.lean | `collision_good` | Lemma 11.2.15 |
| Encoded19.lean | `fh_encoded`, `piece_good`, `theorem_11_2_19` | Theorem 11.2.19 |
| IPExt.lean | `dev_modM_le`, `parseval_IP`, `bias_le_l2`, `ip_dev` | replaces Theorem 11.2.8 |
| Theorem20.lean | `nmExt`, `sd_reduction`, `heavy_piece`, `light_piece`, `bias_total`, `theorem_11_2_20_core` | Theorem 11.2.20 |
| Theorem20Asym.lean | `theorem_11_2_20` (asymptotic form) | Theorem 11.2.20 |

Final statements (flat sources, `n : ℕ+` prime, output in `ZMod M`):
- `theorem_11_2_20_core`: explicit parameters `T, Λ, l, N₀, σ`; error
  `(1/2)(M(6 log p + 6) ε + M/p)` with `ε` written out.
- `theorem_11_2_20`: there is `δ > 0` and `p₀` such that for `p ≥ p₀`, `|S i| ≥ p^{1-δ}`,
  `|S9| ≥ p^{2-2δ}`, `f 0` without fixed points on `S 0`: error `≤ M p^{-δ}`.
  This also shows that the hypotheses of the core theorem can be met.

Differences from the thesis:
- Outer extractor: inner product over `F_p^2`, output `⟨w, y⟩.val mod M`, analysed with the
  XOR lemma's Fourier bound (`lemma44`) used linearly, so that only the average bias over
  `(V, Y)` is needed.
- Circularity: the thesis takes `τ0 < δ1 = 10^{-5} τ(τ0)`. We apply Lemma 11.2.13 only to sets of
  size `p^{2-O(δ1)}`, so the projections have size `≥ p^{1.5}`, and Theorem 11.2.10 is used with
  `N ≥ √p`, `J = 2` fixed (`spBound`, polynomial in `L`).
- Small repairs: `|Π12(A1)| ≥ |A1|/4` (not `= |A1|`); the light/heavy split uses
  `|f^{-1}(f s) ∩ S_i|`; Lemma 11.2.17 is not used.
- Pieces: the thesis splits all nine sources into light and heavy parts; we split only the eight
  sources of `ext₁` (2^8 pieces) and handle the all-light piece with Theorem 11.2.19 and every
  other piece by conditioning on `(x_{-j}, f_j(x_j))` for one heavy `j`.
- Only `f 0` is assumed free of fixed points (the thesis: some `f_j`; the roles are symmetric).
- The statements are for flat sources. Their application in `AdvCB/` first reduces
  general sources to flat ones (`isNMSCond_of_flat`).
