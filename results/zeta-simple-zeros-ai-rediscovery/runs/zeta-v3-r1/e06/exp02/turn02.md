```lean
noncomputable def singletonOrdinateIndices {ι : Type*} [Fintype ι] (g : ι → ℝ) :
    Finset ι := by
  classical
  exact Finset.univ.filter (fun i => ∀ j, g j = g i → j = i)

def ordinateEnergy {ι : Type*} [Fintype ι] (g : ι → ℝ) (K : ℝ → ℝ) : ℝ :=
  ∑ i, ∑ j, K (g i - g j)

theorem finite_ordinate_collision_bound {ι : Type*} [Fintype ι] (g : ι → ℝ)
    (K : ℝ → ℝ) (hpos : ∀ x, 0 ≤ K x) (h0 : K 0 = 1) :
    2 * (Fintype.card ι : ℝ) ≤
      ((singletonOrdinateIndices g).card : ℝ) + ordinateEnergy g K := by
  classical
  let U := singletonOrdinateIndices g
  have row (i : ι) : (2 : ℝ) ≤
      (if i ∈ U then 1 else 0) + ∑ j, K (g i - g j) := by
    by_cases hi : i ∈ U
    · simp only [if_pos hi]
      have h := Finset.single_le_sum (f := fun j => K (g i - g j))
        (fun j _ => hpos _) (Finset.mem_univ i)
      have hh : (1 : ℝ) ≤ ∑ j, K (g i - g j) := by simpa [h0] using h
      linarith
    · simp only [if_neg hi, zero_add]
      have hn : ¬ ∀ j, g j = g i → j = i := by
        simpa [U, singletonOrdinateIndices] using hi
      push Not at hn
      obtain ⟨j, hgj, hji⟩ := hn
      calc
        (2 : ℝ) = ∑ a ∈ ({i, j} : Finset ι), K (g i - g a) := by
          simp [Ne.symm hji, hgj, h0] <;> ring
        _ ≤ ∑ a, K (g i - g a) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun a _ _ => hpos _)
  have hc : (∑ i : ι, if i ∈ U then (1 : ℝ) else 0) = (U.card : ℝ) := by
    rw [← Finset.sum_filter]
    simp
  have h := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset ι)) => row i)
  rw [Finset.sum_add_distrib, hc] at h
  simpa [U, ordinateEnergy, nsmul_eq_mul, mul_comm] using h

theorem listed_ordinate_collision_bound {ι : Type*} [Fintype ι] {T : ℝ}
    (ρ : ι → ℂ) (hcard : Fintype.card ι = zeroCount T)
    (hlisted : ∀ i, ρ i ∈ nontrivialZerosUpTo T)
    (hcover : ∀ z ∈ nontrivialZerosUpTo T, z ∈ Set.range ρ)
    (horder : ∀ i, analyticOrderAt riemannZeta (ρ i) =
      ({j : ι | ρ j = ρ i}.ncard : ℕ))
    (hreflect : ∀ i, ∃ j, ρ j = 1 - (starRingEnd ℂ) (ρ i))
    (K : ℝ → ℝ) (hpos : ∀ x, 0 ≤ K x) (h0 : K 0 = 1) :
    2 * (zeroCount T : ℝ) ≤
      simpleCriticalZeroCount T + ordinateEnergy (fun i => (ρ i).im) K := by
  classical
  let g : ι → ℝ := fun i => (ρ i).im
  let U := singletonOrdinateIndices g
  let S : Set ℂ := {z : ℂ | IsNontrivialZero z ∧ z.re = 1 / 2 ∧
    0 < z.im ∧ z.im ≤ T ∧ analyticOrderAt riemannZeta z = 1}
  have hS : S.Finite := (Set.finite_range ρ).subset (by
    rintro z ⟨hz, _, hp, hT, _⟩
    exact hcover z ⟨hz, hp, hT⟩)
  have hu (i : ↥U) : ∀ j, g j = g i.val → j = i.val := by
    simpa [U, singletonOrdinateIndices] using i.property
  let x : ↥U → ℂ := fun i => ρ i.val
  have hinj : Function.Injective x := by
    intro i j h
    exact Subtype.ext (hu j i.val (congrArg Complex.im h))
  have hs : Set.range x ⊆ S := by
    rintro _ ⟨i, rfl⟩
    obtain ⟨j, hj⟩ := hreflect i.val
    have hg : g j = g i.val := by simp [g, hj]
    have hfix := hj.symm.trans (congrArg ρ (hu i j hg))
    have hre := congrArg Complex.re hfix
    simp at hre
    have hf : {j : ι | ρ j = ρ i.val} = {i.val} := by
      ext j
      change ρ j = ρ i.val ↔ j = i.val
      exact ⟨fun h => hu i j (congrArg Complex.im h), fun h => congrArg ρ h⟩
    have hz := hlisted i.val
    exact ⟨hz.1, by change (ρ i.val).re = 1 / 2; linarith, hz.2.1, hz.2.2,
      by simpa [x, hf] using horder i.val⟩
  have hn : U.card ≤ simpleCriticalZeroCount T := calc
    U.card = (Set.range x).ncard := by
      simpa using (Set.ncard_range_of_injective hinj).symm
    _ ≤ S.ncard := Set.ncard_le_ncard hs hS
  have hnR : (U.card : ℝ) ≤ simpleCriticalZeroCount T := by exact_mod_cast hn
  have h := finite_ordinate_collision_bound g K hpos h0
  rw [hcard] at h
  exact h.trans (add_le_add hnR le_rfl)

theorem tenth_density_of_ordinate_energy (E : ℝ → ℝ)
    (hcollision : ∀ᶠ T in Filter.atTop,
      2 * (zeroCount T : ℝ) ≤ simpleCriticalZeroCount T + E T)
    (henergy : ∀ᶠ T in Filter.atTop, E T ≤ 19 / 10 * (zeroCount T : ℝ)) :
    SimpleCriticalLowerDensityAtLeast (1 / 10) := by
  intro ε hε
  filter_upwards [hcollision, henergy] with T hc he
  have hN : 0 ≤ (zeroCount T : ℝ) := Nat.cast_nonneg _
  nlinarith [mul_nonneg hε.le hN]
```
