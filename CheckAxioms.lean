/-
# Axioms of the final theorems

Run `lake env lean CheckAxioms.lean` after `lake build`. For each theorem in the list, the file prints
the axioms that its proof uses. It fails if one of them is not a standard axiom of Lean
(`propext`, `Classical.choice`, `Quot.sound`). An unfinished proof would show up as `sorryAx`.
-/
import CnmcLean
import Pseudorandom

open Lean Elab Command

run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let theorems : List Name := [
    -- Section 2
    ``Paper.remark_2_4, ``Paper.theorem_2_8, ``Paper.theorem_2_8_full, ``Paper.theorem_2_8_closed,
    ``Paper.theorem_2_8_closed_primes,
    -- Section 4: the explicit code
    ``Paper.theorem_4_3, ``Paper.theorem_4_3_full,
    ``Paper.theorem_4_3_closed, ``Paper.theorem_4_3_closed_full,
    ``Paper.theorem_4_3_closed_primes, ``Paper.theorem_4_3_closed_full_primes, ``Paper.remark_4_5_closed,
    ``Paper.theorem_4_3_b, ``Paper.theorem_4_3_b_full,
    ``Paper.theorem_4_3_b_closed, ``Paper.theorem_4_3_b_closed_full,
    ``Paper.rate_4_3, ``Paper.rate_4_3_b, ``Paper.remark_4_5,
    -- Section 5: the random code
    ``Paper.theorem_5_2, ``Paper.example_9984,
    -- Section 6
    ``Paper.rate_le,
    -- Appendix A: simulation-based security
    ``Paper.proposition_A_3_i, ``Paper.proposition_A_3_ii, ``Paper.proposition_A_3_i_simulator,
    -- Appendix A: leakage
    ``Paper.proposition_A_5, ``Paper.proposition_A_6, ``Paper.leakage_oracles,
    ``Paper.leakage_4_3, ``Paper.leakage_4_3_b, ``Paper.leakage_4_3_closed, ``Paper.leakage_4_3_b_closed,
    ``Paper.leakage_rate_4_3, ``Paper.leakage_rate_4_3_b, ``Paper.leakage_5_2,
    -- Appendix B: lower bounds
    ``Paper.theorem_B_2, ``Paper.corollary_B_3, ``Paper.corollary_B_3_i, ``Paper.corollary_B_3_ii,
    ``Paper.corollary_B_3_iii, ``Paper.corollary_B_4_i, ``Paper.corollary_B_4_ii,
    ``Paper.proposition_B_5, ``Paper.proposition_B_6, ``Paper.proposition_B_6_example,
    ``Paper.corollary_B_7, ``Paper.corollary_B_7_i, ``Paper.corollary_B_7_ii,
    -- Appendix C
    ``Paper.corollary_C_31, ``Paper.corollary_C_31_full, ``Paper.corollary_C_31_closed,
    ``Cnmc.Explicit.theorem_C_21_closed,
    -- Appendix D
    ``Paper.remark_D_14, ``Paper.remark_D_14_attack, ``Paper.remark_D_14_attack_crs]
  for t in theorems do
    let axs ← liftCoreM (collectAxioms t)
    for a in axs do
      unless allowed.contains a do
        throwError "{t} uses the axiom {a}"
    logInfo m!"{t}: {axs.toList}"
  logInfo m!"All {theorems.length} theorems use only standard axioms."
