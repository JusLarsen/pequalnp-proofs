import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_116222_aux

def witness : Circuit :=
  ⟨[⟨.and, [4, 9]⟩, ⟨.or, [5, 6]⟩, ⟨.and, [0, 11]⟩, ⟨.or, [11, 7]⟩, ⟨.and, [1, 13]⟩, ⟨.or, [11, 8]⟩,
    ⟨.and, [2, 15]⟩, ⟨.or, [5, 7]⟩, ⟨.or, [17, 8]⟩, ⟨.and, [3, 18]⟩, ⟨.or, [10, 12]⟩, ⟨.or, [20, 14]⟩,
    ⟨.or, [21, 16]⟩, ⟨.or, [22, 19]⟩], 23⟩

end PEqualNP.Outside.L_meta_116222_aux

theorem PEqualNP.Outside.L_meta_116222 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 17214691 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_116222_aux.witness, ?_, by decide, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_116222_aux.witness]
