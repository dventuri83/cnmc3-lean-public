module

-- Vendored from LeanAPAP (Yaël Dillies, Bhavik Mehta; Apache-2.0), https://github.com/YaelDillies/LeanAPAP, commit ca703d2

public import Mathlib.Data.ZMod.Basic

public section

namespace ZMod
variable {M : Type*} {q : ℕ}

-- FIXME: The LHS has type `Fin (q + 1)`. See
@[simp↓] lemma val_mk (n : ℕ) (hn) : val (n := q + 1) (⟨n, hn⟩ : ZMod (q + 1)) = n := rfl

-- FIXME: The LHS has type `Fin (q + 1)`. See
@[simp] lemma mk_eq_natCast (n : ℕ) (hn) : ⟨n, hn⟩ = (n : ZMod (q + 1)) :=
  (Fin.natCast_eq_mk _).symm

end ZMod
