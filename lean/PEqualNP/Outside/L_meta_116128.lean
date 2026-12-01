import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_116128_aux

def witness : Circuit :=
  ⟨[⟨.and, [0, 6]⟩, ⟨.and, [4, 9]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [1, 12]⟩, ⟨.or, [5, 8]⟩, ⟨.and, [3, 14]⟩,
    ⟨.or, [12, 5]⟩, ⟨.and, [2, 16]⟩, ⟨.or, [10, 11]⟩, ⟨.or, [18, 13]⟩, ⟨.or, [19, 15]⟩, ⟨.or, [20, 17]⟩], 21⟩

end PEqualNP.Outside.L_meta_116128_aux

theorem PEqualNP.Outside.L_meta_116128 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 17079490 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_116128_aux.witness, ?_, by decide, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_116128_aux.witness]
