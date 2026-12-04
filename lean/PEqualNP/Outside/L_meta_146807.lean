import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_146807 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11529215048215953408 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨⟨[⟨.or, [5, 1]⟩, ⟨.and, [6, 0]⟩, ⟨.and, [4, 7]⟩, ⟨.and, [8, 3]⟩, ⟨.and, [7, 9]⟩, ⟨.and, [10, 4]⟩, ⟨.and, [11, 2]⟩], 12⟩, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide +kernel
