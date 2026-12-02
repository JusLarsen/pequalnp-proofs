import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7090 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((2669111290 : Nat) + (1180453595 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((2669111290 : Nat) + (1180453595 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((2669111290 : Nat) + (1180453595 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
        ∀ i, P j i = P k i → Q j k i = P j i) →
      n ≤ cover.card := by
    intro n P Q hP hQ
    have hin : ∀ j, ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if P j i then 1 else 0) :=
      fun j => (h (P j)).1 (hP j)
    choose f hf hfx using hin
    have hinj : Function.Injective f := by
      intro j k hjk
      by_contra hne
      obtain ⟨hQf, hQa⟩ := hQ j k hne
      have hT : Nat.testBit ((2669111290 : Nat) + (1180453595 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
        refine (h (Q j k)).2 ⟨f j, hf j, fun i => ?_⟩
        have e1 := hfx j i
        have e2 := hfx k i
        rw [← hjk] at e2
        by_cases hpq : P j i = P k i
        · rcases e1 with e1 | e1
          · exact Or.inl e1
          · right
            rw [hQa i hpq]
            exact e1
        · rcases e1 with e1 | e1
          · exact Or.inl e1
          · rcases e2 with e2 | e2
            · exact Or.inl e2
            · exfalso
              rw [e1] at e2
              revert hpq e2
              generalize P j i = a
              generalize P k i = b
              cases a <;> cases b <;> decide
      rw [hQf] at hT
      exact Bool.false_ne_true hT
    have hg : Function.Injective (fun j => (⟨f j, hf j⟩ : cover)) :=
      fun j k e => hinj (congrArg Subtype.val e)
    have hle := Fintype.card_le_of_injective _ hg
    simpa [Fintype.card_coe, Fintype.card_fin] using hle
  have hn := key 14 (fun j i => Nat.testBit (([6, 3, 62, 52, 18, 17, 8, 57, 43, 28, 13, 51, 32, 27] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 2, 30, 22, 22, 23, 12, 63, 47, 30, 15, 55, 34, 30, 2, 0, 63, 55, 19, 19, 11, 59, 11, 30, 15, 19, 34, 19, 30, 63, 0, 60, 30, 63, 60, 63, 63, 60, 63, 63, 60, 63, 22, 55, 60, 0, 48, 53, 60, 61, 63, 60, 61, 55, 48, 63, 22, 19, 30, 48, 0, 19, 2, 59, 59, 30, 30, 19, 48, 19, 23, 19, 63, 53, 19, 0, 0, 49, 59, 29, 29, 49, 49, 19, 12, 11, 60, 60, 2, 0, 0, 56, 42, 12, 12, 59, 40, 11, 63, 59, 63, 61, 59, 49, 56, 0, 59, 61, 61, 59, 56, 59, 47, 11, 63, 63, 59, 59, 42, 59, 0, 63, 47, 59, 42, 59, 30, 30, 60, 60, 30, 29, 12, 61, 63, 0, 29, 63, 60, 30, 15, 15, 63, 61, 30, 29, 12, 61, 47, 29, 0, 63, 45, 29, 55, 19, 63, 55, 19, 49, 59, 59, 59, 63, 63, 0, 49, 59, 34, 34, 60, 48, 48, 49, 40, 56, 42, 60, 45, 49, 0, 59, 30, 19, 63, 63, 19, 19, 11, 59, 59, 30, 29, 59, 59, 0] : List Nat).getD (j.val * 14 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
