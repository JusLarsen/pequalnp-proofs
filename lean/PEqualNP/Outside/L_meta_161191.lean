import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_161191 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (868346781481368780 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨⟨[⟨.and, [2, 4]⟩, ⟨.not, [6]⟩, ⟨.and, [7, 2]⟩, ⟨.and, [3, 8]⟩, ⟨.and, [9, 4]⟩, ⟨.or, [10, 1]⟩, ⟨.or, [9, 11]⟩, ⟨.and, [12, 7]⟩], 13⟩, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide +kernel
