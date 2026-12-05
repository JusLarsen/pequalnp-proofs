import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_149081 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12321755121712099071 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨⟨[⟨.not, [1]⟩, ⟨.or, [5, 6]⟩, ⟨.and, [7, 3]⟩, ⟨.not, [8]⟩, ⟨.or, [9, 0]⟩], 10⟩, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide +kernel
