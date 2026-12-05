import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_149911 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18429010879589711820 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨⟨[⟨.or, [5, 4]⟩, ⟨.not, [6]⟩, ⟨.or, [7, 2]⟩, ⟨.and, [8, 1]⟩, ⟨.or, [9, 3]⟩], 10⟩, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide +kernel
