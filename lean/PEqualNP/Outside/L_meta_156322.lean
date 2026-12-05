import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_156322 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297791268360587264 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨⟨[⟨.and, [1, 3]⟩, ⟨.or, [5, 1]⟩, ⟨.or, [6, 4]⟩, ⟨.and, [8, 7]⟩, ⟨.and, [0, 9]⟩, ⟨.not, [10]⟩, ⟨.not, [11]⟩], 12⟩, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide +kernel
