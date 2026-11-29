import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_80002_aux

def witness : Circuit :=
  ⟨[⟨.or, [10, 11]⟩, ⟨.or, [12, 8]⟩, ⟨.or, [13, 9]⟩, ⟨.and, [2, 14]⟩, ⟨.or, [7, 9]⟩, ⟨.or, [16, 10]⟩,
    ⟨.and, [3, 17]⟩, ⟨.or, [12, 7]⟩, ⟨.and, [5, 19]⟩, ⟨.or, [8, 7]⟩, ⟨.and, [1, 21]⟩, ⟨.or, [16, 6]⟩,
    ⟨.and, [4, 23]⟩, ⟨.or, [0, 18]⟩, ⟨.or, [25, 24]⟩, ⟨.or, [26, 15]⟩, ⟨.or, [27, 22]⟩, ⟨.or, [28, 20]⟩], 29⟩

end PEqualNP.Outside.L_meta_80002_aux

theorem PEqualNP.Outside.L_meta_80002 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 53878702527 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_80002_aux.witness, ?_, by decide, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.Monotone2, PEqualNP.Outside.L_meta_80002_aux.witness]
