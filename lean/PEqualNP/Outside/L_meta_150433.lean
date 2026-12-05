import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_150433 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757451553424015359 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨⟨[⟨.and, [0, 2]⟩, ⟨.or, [5, 6]⟩, ⟨.and, [7, 4]⟩, ⟨.not, [8]⟩, ⟨.or, [9, 1]⟩], 10⟩, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide +kernel
