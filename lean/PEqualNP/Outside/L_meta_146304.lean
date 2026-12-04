import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_146304 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446725034119524014 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨⟨[⟨.or, [0, 4]⟩, ⟨.or, [3, 6]⟩, ⟨.not, [2]⟩, ⟨.or, [8, 7]⟩, ⟨.or, [1, 6]⟩, ⟨.and, [9, 10]⟩], 11⟩, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide +kernel
