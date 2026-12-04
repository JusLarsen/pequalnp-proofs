import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_144359 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446462603014373376 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨⟨[⟨.or, [5, 3]⟩, ⟨.or, [3, 6]⟩, ⟨.not, [7]⟩, ⟨.and, [1, 8]⟩, ⟨.not, [9]⟩, ⟨.and, [10, 4]⟩], 11⟩, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide +kernel
