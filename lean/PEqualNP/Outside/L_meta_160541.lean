import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_160541 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446551594750115840 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨⟨[⟨.and, [3, 0]⟩, ⟨.not, [6]⟩, ⟨.and, [7, 2]⟩, ⟨.and, [8, 5]⟩, ⟨.or, [9, 4]⟩, ⟨.and, [5, 9]⟩, ⟨.or, [11, 10]⟩], 12⟩, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide +kernel
