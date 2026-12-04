import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_146293 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (75093208220748 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨⟨[⟨.or, [3, 4]⟩, ⟨.or, [2, 6]⟩, ⟨.or, [4, 0]⟩, ⟨.and, [8, 7]⟩, ⟨.not, [9]⟩, ⟨.and, [10, 1]⟩], 11⟩, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide +kernel
