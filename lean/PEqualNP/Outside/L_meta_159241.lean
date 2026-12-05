import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_159241 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3026605866569695232 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨⟨[⟨.and, [4, 2]⟩, ⟨.and, [6, 1]⟩, ⟨.and, [3, 0]⟩, ⟨.and, [5, 8]⟩, ⟨.not, [7]⟩, ⟨.and, [10, 9]⟩], 11⟩, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide +kernel
