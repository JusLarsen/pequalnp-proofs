import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_151480 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18082216390893301760 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨⟨[⟨.and, [4, 2]⟩, ⟨.or, [6, 3]⟩, ⟨.and, [0, 4]⟩, ⟨.and, [8, 4]⟩, ⟨.and, [2, 7]⟩, ⟨.and, [9, 3]⟩, ⟨.or, [10, 11]⟩], 12⟩, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide +kernel
