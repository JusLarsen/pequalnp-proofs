import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_159946 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18442521884617670655 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨⟨[⟨.not, [2]⟩, ⟨.not, [6]⟩, ⟨.and, [5, 7]⟩, ⟨.or, [4, 5]⟩, ⟨.not, [9]⟩, ⟨.or, [10, 8]⟩, ⟨.or, [11, 3]⟩], 12⟩, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide +kernel
