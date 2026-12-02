import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6896 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((1645665173 : Nat) + (3896191910 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((1645665173 : Nat) + (3896191910 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((1645665173 : Nat) + (3896191910 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((1645665173 : Nat) + (3896191910 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 15 (fun j i => Nat.testBit (([45, 43, 12, 63, 48, 40, 15, 51, 39, 30, 29, 20, 17, 34, 18] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 47, 44, 47, 60, 44, 47, 57, 47, 60, 13, 60, 57, 47, 60, 47, 0, 47, 47, 58, 42, 47, 35, 47, 58, 57, 60, 57, 42, 58, 44, 47, 0, 60, 60, 44, 13, 60, 47, 28, 28, 28, 28, 46, 28, 47, 47, 60, 0, 60, 60, 47, 55, 55, 31, 31, 60, 57, 58, 58, 60, 58, 60, 60, 0, 56, 60, 50, 55, 60, 60, 16, 16, 50, 50, 44, 42, 44, 60, 56, 0, 47, 58, 47, 60, 60, 60, 57, 42, 58, 47, 47, 13, 47, 60, 47, 0, 55, 47, 31, 31, 31, 31, 47, 31, 57, 35, 60, 55, 50, 58, 55, 0, 55, 58, 57, 55, 19, 50, 50, 47, 47, 47, 55, 55, 47, 47, 55, 0, 55, 55, 55, 55, 38, 55, 60, 58, 28, 31, 60, 60, 31, 58, 55, 0, 31, 28, 31, 58, 26, 13, 57, 28, 31, 60, 60, 31, 57, 55, 31, 0, 28, 21, 60, 31, 60, 60, 28, 60, 16, 60, 31, 55, 55, 28, 28, 0, 21, 54, 22, 57, 57, 28, 57, 16, 57, 31, 19, 55, 31, 21, 21, 0, 50, 19, 47, 42, 46, 58, 50, 42, 47, 50, 38, 58, 60, 54, 50, 0, 50, 60, 58, 28, 58, 50, 58, 31, 50, 55, 26, 31, 22, 19, 50, 0] : List Nat).getD (j.val * 15 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
