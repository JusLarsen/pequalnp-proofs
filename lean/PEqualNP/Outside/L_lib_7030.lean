import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7030 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((372500722 : Nat) + (1330013073 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((372500722 : Nat) + (1330013073 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((372500722 : Nat) + (1330013073 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((372500722 : Nat) + (1330013073 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 14 (fun j i => Nat.testBit (([4, 41, 13, 59, 62, 14, 49, 16, 1, 32, 39, 28, 26, 11] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 44, 12, 63, 60, 12, 53, 0, 0, 0, 38, 12, 30, 12, 44, 0, 9, 43, 63, 47, 33, 48, 33, 33, 47, 61, 43, 43, 12, 9, 0, 63, 63, 12, 61, 29, 9, 44, 47, 29, 31, 9, 63, 43, 63, 0, 63, 63, 51, 51, 51, 51, 63, 63, 27, 43, 60, 63, 63, 63, 0, 30, 63, 60, 63, 60, 63, 60, 30, 63, 12, 47, 12, 63, 30, 0, 63, 30, 12, 44, 47, 30, 30, 10, 53, 33, 61, 51, 63, 63, 0, 48, 33, 48, 55, 61, 51, 51, 0, 48, 29, 51, 60, 30, 48, 0, 0, 48, 55, 24, 24, 27, 0, 33, 9, 51, 63, 12, 33, 0, 0, 33, 37, 29, 27, 9, 0, 33, 44, 51, 60, 44, 48, 48, 33, 0, 38, 60, 48, 43, 38, 47, 47, 63, 63, 47, 55, 55, 37, 38, 0, 63, 63, 47, 12, 61, 29, 63, 60, 30, 61, 24, 29, 60, 63, 0, 30, 31, 30, 43, 31, 27, 30, 30, 51, 24, 27, 48, 63, 30, 0, 27, 12, 43, 9, 43, 63, 10, 51, 27, 9, 43, 47, 31, 27, 0] : List Nat).getD (j.val * 14 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
