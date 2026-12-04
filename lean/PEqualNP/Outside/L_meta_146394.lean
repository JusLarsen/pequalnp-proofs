import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_146394 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17216961134876216320 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨⟨[⟨.and, [3, 1]⟩, ⟨.or, [6, 5]⟩, ⟨.and, [7, 5]⟩, ⟨.and, [8, 0]⟩, ⟨.or, [1, 9]⟩, ⟨.and, [10, 7]⟩, ⟨.and, [11, 6]⟩, ⟨.or, [12, 11]⟩], 13⟩, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide +kernel
