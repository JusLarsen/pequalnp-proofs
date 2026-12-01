import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_119958_aux

def witness : Circuit :=
  ⟨[⟨.or, [4, 3]⟩, ⟨.or, [7, 6]⟩, ⟨.and, [8, 3]⟩, ⟨.not, [10]⟩, ⟨.and, [4, 9]⟩, ⟨.or, [12, 14]⟩,
    ⟨.and, [13, 11]⟩, ⟨.or, [10, 2]⟩, ⟨.and, [5, 17]⟩, ⟨.or, [15, 16]⟩, ⟨.or, [19, 18]⟩], 20⟩

end PEqualNP.Outside.L_meta_119958_aux

theorem PEqualNP.Outside.L_meta_119958 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18128070 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_119958_aux.witness, ?_, by decide, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_119958_aux.witness]
