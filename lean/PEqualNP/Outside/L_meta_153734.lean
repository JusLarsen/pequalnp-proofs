import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_153734 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18229709278506184704 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨⟨[⟨.or, [2, 1]⟩, ⟨.and, [6, 4]⟩, ⟨.and, [5, 7]⟩, ⟨.and, [8, 6]⟩, ⟨.or, [3, 9]⟩, ⟨.or, [8, 2]⟩, ⟨.and, [11, 10]⟩], 12⟩, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide +kernel
