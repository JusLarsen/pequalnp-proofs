import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_161839 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18302628889626673152 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨⟨[⟨.and, [4, 3]⟩, ⟨.and, [6, 2]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [5, 7]⟩, ⟨.or, [9, 8]⟩, ⟨.and, [10, 6]⟩], 11⟩, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide +kernel
