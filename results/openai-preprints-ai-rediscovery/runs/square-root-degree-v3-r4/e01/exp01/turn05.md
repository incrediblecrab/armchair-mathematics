```lean
private def cubMajZ (x : Cube (Fin 3)) : ℤ :=
  if (x 0 && x 1) || (x 0 && x 2) || (x 1 && x 2) then -1 else 1

private def cubSignZ (b : Bool) : ℤ := if b then -1 else 1

private theorem cubSignZ_cast (b : Bool) : (cubSignZ b : ℝ) = sign b := by
  cases b <;> norm_num [cubSignZ, sign]

private def cubMajNum (s : Finset (Fin 3)) : ℤ :=
  ∑ x : Cube (Fin 3), cubMajZ x * ∏ j ∈ s, cubSignZ (x j)

private theorem cubMaj_single_num : ∀ i : Fin 3, cubMajNum {i} = 4 := by decide
private theorem cubMaj_top_num : cubMajNum Finset.univ = -4 := by decide

theorem singletonSum_three_halves_attained :
    ∃ f : Cube (Fin 3) → ℝ,
      IsBoolean f ∧ fourierDegree f = 3 ∧ singletonSum f = 3 / 2 := by
  classical
  let f : Cube (Fin 3) → ℝ := fun x => (cubMajZ x : ℝ)
  have hc (s : Finset (Fin 3)) :
      fourierCoeff f s = (8 : ℝ)⁻¹ * (cubMajNum s : ℝ) := by
    norm_num [fourierCoeff, average, character, cubMajNum, f, Cube, cubSignZ_cast,
      Fintype.card_fun]
    apply Finset.sum_congr
    · ext x
      simp
    · intro x _
      rfl
  have htop : fourierCoeff f Finset.univ = -(1 / 2) := by
    rw [hc, cubMaj_top_num]
    norm_num
  have hsing (i : Fin 3) : fourierCoeff f {i} = 1 / 2 := by
    rw [hc, cubMaj_single_num]
    norm_num
  refine ⟨f, ?_, ?_, ?_⟩
  · intro x
    dsimp [f, cubMajZ]
    split <;> norm_num
  · unfold fourierDegree
    apply le_antisymm
    · apply Finset.sup_le
      intro s _
      simpa using Finset.card_le_univ s
    · have hm : (Finset.univ : Finset (Fin 3)) ∈
          Finset.univ.filter (fun s : Finset (Fin 3) => fourierCoeff f s ≠ 0) := by
        norm_num [htop]
      simpa using Finset.le_sup (f := Finset.card) hm
  · norm_num [singletonSum, hsing]
```
