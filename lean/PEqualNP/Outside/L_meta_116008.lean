import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_116008_aux

def witness : Circuit :=
  ⟨[⟨.or, [3, 4]⟩, ⟨.or, [10, 2]⟩, ⟨.and, [8, 11]⟩, ⟨.or, [6, 5]⟩, ⟨.or, [10, 1]⟩, ⟨.or, [14, 0]⟩,
    ⟨.and, [7, 15]⟩, ⟨.or, [13, 16]⟩, ⟨.or, [17, 12]⟩], 18⟩

end PEqualNP.Outside.L_meta_116008_aux

theorem PEqualNP.Outside.L_meta_116008 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16231655 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_116008_aux.witness, ?_, by decide, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_116008_aux.witness]
