import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_152575 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073698410410 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨⟨[⟨.and, [0, 4]⟩, ⟨.or, [3, 5]⟩, ⟨.or, [0, 4]⟩, ⟨.not, [6]⟩, ⟨.and, [9, 8]⟩, ⟨.or, [7, 10]⟩], 11⟩, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide +kernel
