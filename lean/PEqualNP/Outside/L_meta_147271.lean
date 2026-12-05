import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_147271 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1225072923631441237 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨⟨[⟨.and, [5, 1]⟩, ⟨.and, [4, 6]⟩, ⟨.or, [7, 0]⟩, ⟨.not, [3]⟩, ⟨.and, [4, 9]⟩, ⟨.or, [8, 10]⟩, ⟨.not, [11]⟩], 12⟩, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide +kernel
