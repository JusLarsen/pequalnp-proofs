import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_120122_aux

def witness : Circuit :=
  ⟨[⟨.or, [9, 0]⟩, ⟨.or, [10, 10]⟩, ⟨.or, [4, 6]⟩, ⟨.not, [10]⟩, ⟨.or, [11, 2]⟩, ⟨.or, [13, 12]⟩,
    ⟨.or, [3, 15]⟩, ⟨.or, [1, 14]⟩, ⟨.or, [17, 5]⟩, ⟨.and, [16, 18]⟩], 19⟩

end PEqualNP.Outside.L_meta_120122_aux

theorem PEqualNP.Outside.L_meta_120122 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18398690 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_120122_aux.witness, ?_, by decide, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_120122_aux.witness]
