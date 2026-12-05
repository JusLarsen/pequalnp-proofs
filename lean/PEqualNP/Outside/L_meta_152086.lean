import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_152086 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14766740231630356480 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨⟨[⟨.and, [0, 5]⟩, ⟨.and, [6, 4]⟩, ⟨.not, [3]⟩, ⟨.and, [1, 4]⟩, ⟨.and, [8, 7]⟩, ⟨.or, [9, 10]⟩], 11⟩, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide +kernel
