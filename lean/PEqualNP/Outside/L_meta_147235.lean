import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_147235 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4938272343467771016 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨⟨[⟨.and, [1, 3]⟩, ⟨.and, [6, 0]⟩, ⟨.not, [7]⟩, ⟨.or, [3, 0]⟩, ⟨.and, [8, 9]⟩, ⟨.and, [10, 1]⟩], 11⟩, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide +kernel
