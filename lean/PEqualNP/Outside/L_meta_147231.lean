import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_147231 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4222189075431428 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 9 := by
  refine ⟨⟨[⟨.and, [1, 0]⟩, ⟨.not, [6]⟩, ⟨.and, [1, 7]⟩, ⟨.or, [8, 2]⟩, ⟨.or, [9, 5]⟩, ⟨.not, [2]⟩, ⟨.not, [3]⟩, ⟨.and, [12, 11]⟩, ⟨.and, [13, 10]⟩], 14⟩, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide +kernel
