import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_79910_aux

def witness : Circuit :=
  ⟨[⟨.and, [2, 11]⟩, ⟨.or, [10, 11]⟩, ⟨.and, [5, 13]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [15, 11]⟩, ⟨.and, [0, 16]⟩,
    ⟨.or, [6, 8]⟩, ⟨.or, [18, 9]⟩, ⟨.and, [1, 19]⟩, ⟨.or, [15, 9]⟩, ⟨.and, [4, 21]⟩, ⟨.or, [18, 13]⟩,
    ⟨.and, [3, 23]⟩, ⟨.or, [12, 14]⟩, ⟨.or, [25, 17]⟩, ⟨.or, [26, 20]⟩, ⟨.or, [27, 22]⟩, ⟨.or, [28, 24]⟩], 29⟩

end PEqualNP.Outside.L_meta_79910_aux

theorem PEqualNP.Outside.L_meta_79910 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 51738182499 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_79910_aux.witness, ?_, by decide, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.Monotone2, PEqualNP.Outside.L_meta_79910_aux.witness]
