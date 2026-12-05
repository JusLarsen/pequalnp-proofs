import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_159550 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744072853909247 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨⟨[⟨.not, [4]⟩, ⟨.and, [6, 0]⟩, ⟨.not, [3]⟩, ⟨.or, [8, 7]⟩, ⟨.or, [5, 9]⟩, ⟨.or, [10, 7]⟩, ⟨.or, [11, 1]⟩], 12⟩, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide +kernel
