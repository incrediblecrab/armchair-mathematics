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

-- from e06/library/l00
theorem tenth_density_of_ordinate_energy (E : ℝ → ℝ)
    (hcollision : ∀ᶠ T in Filter.atTop,
      2 * (zeroCount T : ℝ) ≤ simpleCriticalZeroCount T + E T)
    (henergy : ∀ᶠ T in Filter.atTop, E T ≤ 19 / 10 * (zeroCount T : ℝ)) :
    SimpleCriticalLowerDensityAtLeast (1 / 10) := by
  intro ε hε
  filter_upwards [hcollision, henergy] with T hc he
  have hN : 0 ≤ (zeroCount T : ℝ) := Nat.cast_nonneg _
  nlinarith [mul_nonneg hε.le hN]

namespace ContourTest

noncomputable def F : Polynomial ℂ :=
  (Polynomial.X - 1) * (Polynomial.X - 2) * (Polynomial.X - 3) *
    (Polynomial.X ^ 2 + 1)

def p (a : Fin 5 → ℝ) (z : ℂ) : ℂ :=
  (a 0 : ℂ) + z * ((a 1 : ℂ) + z * ((a 2 : ℂ) + z * ((a 3 : ℂ) + z * (a 4 : ℂ))))

noncomputable def residueSum (a : Fin 5 → ℝ) : ℝ :=
  let q := fun z : ℂ => (p a z * F.derivative.eval z) ^ 2
  (q 1 + q 2 + q 3 + q Complex.I + q (-Complex.I)).re

def coords (a : Fin 5 → ℝ) : Fin 5 → ℝ :=
  ![4 * (a 0 + a 1 + a 2 + a 3 + a 4),
    -5 * (a 0 + 2 * a 1 + 4 * a 2 + 8 * a 3 + 16 * a 4),
    20 * (a 0 + 3 * a 1 + 9 * a 2 + 27 * a 3 + 81 * a 4),
    -20 * (a 0 - a 2 + a 4), -20 * (a 1 - a 3)]

def coordMap : (Fin 5 → ℝ) →ₗ[ℝ] (Fin 5 → ℝ) where
  toFun := coords
  map_add' a b := by funext i; fin_cases i <;> simp [coords, Fin.isValue] <;> ring
  map_smul' t a := by funext i; fin_cases i <;> simp [coords, Fin.isValue] <;> ring

theorem coordMap_injective : Function.Injective coordMap := by
  intro a b h
  have he (i : Fin 5) : coords a i = coords b i := congrFun h i
  have h0 := he 0
  have h1 := he 1
  have h2 := he 2
  have h3 := he 3
  have h4 := he 4
  norm_num [coords, Fin.isValue] at h0 h1 h2 h3 h4
  have hall : a 0 = b 0 ∧ a 1 = b 1 ∧ a 2 = b 2 ∧ a 3 = b 3 ∧ a 4 = b 4 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith only [h0, h1, h2, h3, h4]
  obtain ⟨e0, e1, e2, e3, e4⟩ := hall
  funext i
  fin_cases i
  · exact e0
  · exact e1
  · exact e2
  · exact e3
  · exact e4

theorem test_diagonalization :
    ∃ e : (Fin 5 → ℝ) ≃ₗ[ℝ] (Fin 5 → ℝ), ∀ a,
      residueSum a = (e a 0)^2 + (e a 1)^2 + (e a 2)^2 +
        2 * (e a 3)^2 - 2 * (e a 4)^2 := by
  have hs : Function.Surjective coordMap :=
    LinearMap.injective_iff_surjective.mp coordMap_injective
  refine ⟨LinearEquiv.ofBijective coordMap ⟨coordMap_injective, hs⟩, ?_⟩
  intro a
  change residueSum a = (coords a 0)^2 + (coords a 1)^2 + (coords a 2)^2 +
    2 * (coords a 3)^2 - 2 * (coords a 4)^2
  have hd : F.derivative.eval 1 = 4 ∧ F.derivative.eval 2 = -5 ∧
      F.derivative.eval 3 = 20 ∧ F.derivative.eval Complex.I = -20 ∧
      F.derivative.eval (-Complex.I) = -20 := by
    norm_num [F, pow_two, Polynomial.derivative_mul, Complex.ext_iff,
      Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im]
  obtain ⟨h1, h2, h3, hi, hni⟩ := hd
  norm_num [residueSum, h1, h2, h3, hi, hni, coords, Fin.isValue, p, pow_two,
    Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im]
  ring

end ContourTest



end Problem
