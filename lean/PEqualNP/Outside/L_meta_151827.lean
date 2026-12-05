import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_151827 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11574515615022489760 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨⟨[⟨.not, [4]⟩, ⟨.and, [3, 6]⟩, ⟨.and, [7, 5]⟩, ⟨.or, [0, 8]⟩, ⟨.or, [9, 0]⟩, ⟨.and, [2, 10]⟩, ⟨.and, [11, 10]⟩], 12⟩, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide +kernel
