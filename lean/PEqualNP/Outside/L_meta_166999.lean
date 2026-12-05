import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

namespace PEqualNP.Outside.L_meta_166999

def circuit : Circuit where
  gates := [⟨.and, [1, 3]⟩, ⟨.or, [5, 6]⟩, ⟨.not, [2]⟩,
    ⟨.and, [1, 7]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [10, 4]⟩, ⟨.not, [11]⟩]
  output := 12

end PEqualNP.Outside.L_meta_166999

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem PEqualNP.Outside.L_meta_166999 :
    HasCircuitSize 6 (fun x : Fin 6 → Bool =>
      (3472556784205496319 : ℕ).testBit (tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_166999.circuit, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_166999.circuit, List.mem_cons,
      List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
