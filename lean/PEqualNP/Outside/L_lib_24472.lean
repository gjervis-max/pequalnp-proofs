import Mathlib.Logic.Equiv.Fintype

theorem PEqualNP.Outside.L_lib_24472 : (∀ (v : ℕ) (S S' : Finset (Fin v)), S.card = S'.card →
  ∃ π : Equiv.Perm (Fin v), S.map π.toEmbedding = S') := by
  intro v S T h
  exact Equiv.Perm.exists_map_finset_eq S T h
