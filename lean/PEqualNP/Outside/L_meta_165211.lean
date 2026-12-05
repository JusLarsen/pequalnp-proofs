import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_165211 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12681869368007527679 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨⟨[⟨.or, [1, 4]⟩, ⟨.and, [0, 4]⟩, ⟨.not, [3]⟩, ⟨.not, [2]⟩, ⟨.and, [9, 6]⟩, ⟨.or, [10, 7]⟩, ⟨.or, [8, 11]⟩], 12⟩, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide +kernel
