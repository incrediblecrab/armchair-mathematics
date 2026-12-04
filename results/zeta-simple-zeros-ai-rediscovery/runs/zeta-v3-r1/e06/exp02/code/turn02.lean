import Mathlib

namespace Problem

open Complex Set

noncomputable section

def IsNontrivialZero (ρ : ℂ) : Prop := riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1

def zetaZeroOrder (ρ : ℂ) : ℕ := (analyticOrderAt riemannZeta ρ).toNat

def nontrivialZerosUpTo (T : ℝ) : Set ℂ := {ρ | IsNontrivialZero ρ ∧ 0 < ρ.im ∧ ρ.im ≤ T}

def zeroCount (T : ℝ) : ℕ := ∑ᶠ ρ ∈ nontrivialZerosUpTo T, zetaZeroOrder ρ

def simpleCriticalZeroCount (T : ℝ) : ℕ :=
  {ρ : ℂ | IsNontrivialZero ρ ∧ ρ.re = 1 / 2 ∧ 0 < ρ.im ∧ ρ.im ≤ T ∧ analyticOrderAt riemannZeta ρ = 1}.ncard

def SimpleCriticalLowerDensityAtLeast (κ : ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ T in Filter.atTop, (κ - ε) * (zeroCount T : ℝ) ≤ simpleCriticalZeroCount T

end


-- from e01/library/l00
theorem density_of_nonpos {κ : ℝ} (hκ : κ ≤ 0) : SimpleCriticalLowerDensityAtLeast κ := by
  intro ε hε
  apply Filter.Eventually.of_forall
  intro T
  have hmul : (κ - ε) * (zeroCount T : ℝ) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hκ.trans hε.le)) (Nat.cast_nonneg _)
  exact hmul.trans (Nat.cast_nonneg _)

-- from e02/library/l00
theorem singleton_zero_of_reflection (Z : Multiset ℂ) (hone : Z.card = 1)
    (hreflect : ∀ ρ ∈ Z, 1 - (starRingEnd ℂ) ρ ∈ Z) :
    ∃ ρ : ℂ, Z = {ρ} ∧ ρ.re = 1 / 2 ∧ Z.count ρ = 1 := by
  classical
  obtain ⟨ρ, rfl⟩ : ∃ ρ : ℂ, Z = {ρ} := Multiset.card_eq_one.mp hone
  have hfix : 1 - (starRingEnd ℂ) ρ = ρ := by
    simpa using hreflect ρ (by simp)
  have hre := congrArg Complex.re hfix
  simp at hre
  exact ⟨ρ, rfl, by linarith, by simp⟩

-- from e02/library/l01
theorem certified_family_le_simpleCriticalZeroCount {T : ℝ} {k : ℕ}
    (hN : 0 < zeroCount T) (D : Fin k → Set ℂ) (Z : Fin k → Multiset ℂ)
    (hdisj : Pairwise fun i j => Disjoint (D i) (D j))
    (hone : ∀ i, (Z i).card = 1)
    (hreflect : ∀ i, ∀ ρ ∈ Z i, 1 - (starRingEnd ℂ) ρ ∈ Z i)
    (hlisted : ∀ i, ∀ ρ ∈ Z i, ρ ∈ D i ∧ ρ ∈ nontrivialZerosUpTo T ∧
      analyticOrderAt riemannZeta ρ = (Z i).count ρ) :
    k ≤ simpleCriticalZeroCount T := by
  classical
  let S : Set ℂ := {ρ : ℂ | IsNontrivialZero ρ ∧ ρ.re = 1 / 2 ∧
    0 < ρ.im ∧ ρ.im ≤ T ∧ analyticOrderAt riemannZeta ρ = 1}
  change k ≤ S.ncard
  rw [zeroCount, finsum_mem_def] at hN
  have hfin : (Function.support ((nontrivialZerosUpTo T).indicator zetaZeroOrder)).Finite := by
    by_contra hinf
    exact (ne_of_gt hN) (finsum_of_not_hasFiniteSupport hinf)
  have hS : S.Finite := hfin.subset (by
    rintro ρ ⟨hz, _, hpos, hle, hord⟩
    have hm : ρ ∈ nontrivialZerosUpTo T := ⟨hz, hpos, hle⟩
    change (nontrivialZerosUpTo T).indicator zetaZeroOrder ρ ≠ 0
    rw [Set.indicator_of_mem hm]
    simp [zetaZeroOrder, hord])
  have hw (i : Fin k) : ∃ ρ ∈ D i, ρ ∈ S := by
    obtain ⟨ρ, heq⟩ := Multiset.card_eq_one.mp (hone i)
    have hm : ρ ∈ Z i := by simp [heq]
    have hfix : 1 - (starRingEnd ℂ) ρ = ρ := by
      simpa [heq] using hreflect i ρ hm
    have hre := congrArg Complex.re hfix
    simp at hre
    obtain ⟨hd, hz, hord⟩ := hlisted i ρ hm
    exact ⟨ρ, hd, hz.1, by linarith, hz.2.1, hz.2.2, by simpa [heq] using hord⟩
  choose x hxD hxS using hw
  have hinj : Function.Injective x := by
    intro i j heq
    by_contra hne
    exact Set.disjoint_left.mp (hdisj hne) (hxD i) (heq.symm ▸ hxD j)
  calc
    k = (Set.range x).ncard := by
      simpa using (Set.ncard_range_of_injective hinj).symm
    _ ≤ S.ncard := Set.ncard_le_ncard (by rintro _ ⟨i, rfl⟩; exact hxS i) hS

-- from e04/library/l00
theorem answer (κ : ℝ) (hκ : κ = 0) : SimpleCriticalLowerDensityAtLeast κ :=
  density_of_nonpos (le_of_eq hκ)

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



end Problem
