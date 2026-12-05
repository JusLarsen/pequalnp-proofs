import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_156901 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744072367312895 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨⟨[⟨.and, [2, 3]⟩, ⟨.not, [6]⟩, ⟨.or, [5, 7]⟩, ⟨.or, [8, 7]⟩, ⟨.and, [4, 0]⟩, ⟨.and, [10, 3]⟩, ⟨.or, [11, 9]⟩], 12⟩, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide +kernel
