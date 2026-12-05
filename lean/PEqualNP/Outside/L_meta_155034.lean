import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_155034 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17215272255823544320 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨⟨[⟨.or, [3, 2]⟩, ⟨.or, [1, 0]⟩, ⟨.and, [7, 6]⟩, ⟨.and, [1, 0]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [10, 5]⟩], 11⟩, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide +kernel
