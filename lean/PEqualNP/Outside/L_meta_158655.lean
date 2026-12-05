import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_158655 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (72076285752381696 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨⟨[⟨.and, [4, 3]⟩, ⟨.and, [6, 2]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [8, 7]⟩, ⟨.not, [9]⟩, ⟨.or, [10, 8]⟩, ⟨.and, [3, 11]⟩, ⟨.and, [12, 10]⟩], 13⟩, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide +kernel
