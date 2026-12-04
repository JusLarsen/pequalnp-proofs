import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_142625 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1431655680 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨⟨[⟨.or, [4, 3]⟩, ⟨.or, [0, 5]⟩, ⟨.not, [7]⟩, ⟨.and, [6, 8]⟩], 9⟩, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide +kernel
