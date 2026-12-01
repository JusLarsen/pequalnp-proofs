import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_120164_aux

def witness : Circuit :=
  ⟨[⟨.or, [8, 4]⟩, ⟨.or, [3, 9]⟩, ⟨.or, [11, 10]⟩, ⟨.not, [12]⟩, ⟨.or, [6, 13]⟩, ⟨.and, [11, 10]⟩,
    ⟨.or, [15, 14]⟩, ⟨.or, [5, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_120164_aux

theorem PEqualNP.Outside.L_meta_120164 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 8 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20290791 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_120164_aux.witness, ?_, by decide, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_120164_aux.witness]
