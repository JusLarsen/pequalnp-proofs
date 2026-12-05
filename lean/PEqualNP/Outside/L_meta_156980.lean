import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_156980 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14973571288127033280 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨⟨[⟨.or, [4, 2]⟩, ⟨.and, [6, 1]⟩, ⟨.not, [2]⟩, ⟨.and, [8, 3]⟩, ⟨.or, [7, 9]⟩, ⟨.or, [10, 7]⟩], 11⟩, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide +kernel
