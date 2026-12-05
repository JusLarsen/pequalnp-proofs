import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_159517 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297829383546792618 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨⟨[⟨.not, [5]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [0, 6]⟩, ⟨.and, [8, 3]⟩, ⟨.and, [7, 9]⟩, ⟨.or, [10, 0]⟩], 11⟩, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide +kernel
