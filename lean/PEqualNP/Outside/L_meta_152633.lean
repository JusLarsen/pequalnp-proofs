import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_152633 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4919150516556009745 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨⟨[⟨.and, [1, 5]⟩, ⟨.or, [4, 1]⟩, ⟨.not, [7]⟩, ⟨.not, [0]⟩, ⟨.or, [6, 8]⟩, ⟨.and, [9, 10]⟩], 11⟩, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide +kernel
