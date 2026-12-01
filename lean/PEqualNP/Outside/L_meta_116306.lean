import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_116306_aux

def witness : Circuit :=
  ⟨[⟨.or, [3, 4]⟩, ⟨.or, [1, 6]⟩, ⟨.or, [2, 5]⟩, ⟨.or, [11, 7]⟩, ⟨.and, [9, 10]⟩, ⟨.and, [12, 11]⟩,
    ⟨.or, [13, 12]⟩, ⟨.or, [8, 0]⟩, ⟨.or, [15, 14]⟩, ⟨.and, [17, 16]⟩, ⟨.or, [19, 18]⟩], 20⟩

end PEqualNP.Outside.L_meta_116306_aux

theorem PEqualNP.Outside.L_meta_116306 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 17312039 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_116306_aux.witness, ?_, by decide, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_116306_aux.witness]
