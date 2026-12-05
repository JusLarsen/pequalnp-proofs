import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_153010 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (23925739440066640 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨⟨[⟨.not, [5]⟩, ⟨.and, [6, 0]⟩, ⟨.or, [0, 7]⟩, ⟨.and, [3, 5]⟩, ⟨.or, [2, 5]⟩, ⟨.or, [8, 9]⟩, ⟨.not, [11]⟩, ⟨.and, [10, 12]⟩], 13⟩, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide +kernel
