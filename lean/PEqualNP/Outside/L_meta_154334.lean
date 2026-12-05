import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_154334 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (228694123663359 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨⟨[⟨.or, [1, 4]⟩, ⟨.not, [6]⟩, ⟨.and, [3, 7]⟩, ⟨.and, [8, 2]⟩, ⟨.or, [9, 4]⟩, ⟨.not, [10]⟩], 11⟩, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide +kernel
