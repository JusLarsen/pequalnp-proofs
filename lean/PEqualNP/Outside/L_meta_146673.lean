import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_146673 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1099259965695 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨⟨[⟨.and, [4, 5]⟩, ⟨.or, [6, 5]⟩, ⟨.and, [7, 5]⟩, ⟨.or, [3, 6]⟩, ⟨.not, [9]⟩, ⟨.not, [8]⟩, ⟨.and, [11, 2]⟩, ⟨.or, [10, 12]⟩], 13⟩, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide +kernel
