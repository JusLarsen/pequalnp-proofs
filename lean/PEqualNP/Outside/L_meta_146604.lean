import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_146604 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13546752035012197171 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨⟨[⟨.and, [5, 4]⟩, ⟨.not, [1]⟩, ⟨.not, [6]⟩, ⟨.and, [3, 0]⟩, ⟨.or, [3, 8]⟩, ⟨.or, [9, 7]⟩, ⟨.not, [10]⟩, ⟨.or, [12, 11]⟩], 13⟩, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide +kernel
