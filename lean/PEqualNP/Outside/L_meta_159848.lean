import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_159848 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297829382473039807 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨⟨[⟨.or, [0, 2]⟩, ⟨.and, [6, 1]⟩, ⟨.or, [7, 6]⟩, ⟨.and, [8, 0]⟩, ⟨.or, [7, 5]⟩, ⟨.or, [4, 10]⟩, ⟨.not, [11]⟩, ⟨.or, [12, 9]⟩], 13⟩, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide +kernel
