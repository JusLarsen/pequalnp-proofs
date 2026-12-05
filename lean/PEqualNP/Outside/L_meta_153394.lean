import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_153394 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (361711902172122895 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨⟨[⟨.not, [5]⟩, ⟨.or, [0, 6]⟩, ⟨.and, [7, 4]⟩, ⟨.or, [8, 2]⟩, ⟨.not, [9]⟩], 10⟩, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide +kernel
