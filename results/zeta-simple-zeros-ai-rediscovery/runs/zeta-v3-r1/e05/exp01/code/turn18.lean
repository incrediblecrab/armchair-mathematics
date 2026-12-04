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

open MeasureTheory

noncomputable def mellinArg (v : ℝ) : ℂ := 2 + (v : ℂ) * Complex.I

noncomputable def mellinKernel (x v : ℝ) : ℂ :=
  Complex.exp (16 * mellinArg v ^ 2) * ((x : ℂ) ^ (-mellinArg v) / mellinArg v)

theorem mellinKernel_norm {x : ℝ} (hx : 1 ≤ x) (v : ℝ) :
    ‖mellinKernel x v‖ ≤ Real.exp (64 - 16 * v ^ 2) := by
  have hr : (mellinArg v).re = 2 := by simp [mellinArg]
  have hn : 2 ≤ ‖mellinArg v‖ := hr ▸ Complex.re_le_norm (mellinArg v)
  have he : (16 * mellinArg v ^ 2).re = 64 - 16 * v ^ 2 := by
    norm_num [mellinArg, pow_two, Complex.mul_re, Complex.mul_im] <;> ring
  have hp : ‖(x : ℂ) ^ (-mellinArg v)‖ ≤ 1 := by
    have hx' : 0 < x := by linarith
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hx', Real.rpow_def_of_pos hx',
      Complex.neg_re, hr]
    calc
      _ ≤ Real.exp 0 := Real.exp_le_exp.mpr
        (mul_nonpos_of_nonneg_of_nonpos (Real.log_nonneg hx) (by norm_num))
      _ = _ := Real.exp_zero
  have hdiv : ‖(x : ℂ) ^ (-mellinArg v) / mellinArg v‖ ≤ 1 := by
    rw [norm_div]
    exact (div_le_one (by linarith : 0 < ‖mellinArg v‖)).mpr (by linarith)
  unfold mellinKernel
  rw [norm_mul, Complex.norm_exp, he]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hdiv
    (Real.exp_pos (64 - 16 * v ^ 2)).le

theorem mellinPacket_gaussian_majorant {T C x v : ℝ} (hx : 1 ≤ x)
    (N : ℕ) (D : ℂ)
    (hD : let P := C * (6*T)^4 * Real.exp (3*(2+|v|) + (2+|v|)^2)
          ‖D‖ ≤ (N.factorial : ℝ) * (P*P) / (T / (64*(1+|v|)))^N)
    (hT : 0 < T) :
    ‖mellinKernel x v * D‖ ≤
      ((N.factorial : ℝ) * C^2 * (6*T)^8 * (64/T)^N *
        Real.exp (84 + (14 + (N : ℝ))^2 / 4)) * Real.exp (-v^2) := by
  let U := 3*(2+|v|) + (2+|v|)^2
  let K := (N.factorial : ℝ) * C^2 * (6*T)^8 * (64/T)^N
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hscale : ((T / (64*(1+|v|)))^N)⁻¹ = (64/T)^N * (1+|v|)^N := by
    simp [div_eq_mul_inv, mul_pow, mul_comm, mul_left_comm, mul_assoc]
  have hp : (1+|v|)^N ≤ Real.exp ((N : ℝ)*|v|) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp |v|]) _
  have hg : Real.exp (64-16*v^2) * Real.exp U * Real.exp U * (1+|v|)^N ≤
      Real.exp (84 + (14+(N : ℝ))^2/4) * Real.exp (-v^2) := by
    calc
      _ ≤ Real.exp (64-16*v^2) * Real.exp U * Real.exp U *
          Real.exp ((N : ℝ)*|v|) := mul_le_mul_of_nonneg_left hp (by positivity)
      _ ≤ _ := by
        simp only [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        dsimp [U]
        nlinarith only [sq_nonneg ((14+(N : ℝ))/2 - |v|), sq_abs v, sq_nonneg v]
  let P := C * (6*T)^4 * Real.exp U
  change ‖D‖ ≤ (N.factorial : ℝ) * (P*P) / (T / (64*(1+|v|)))^N at hD
  rw [norm_mul]
  calc
    _ ≤ Real.exp (64-16*v^2) * ((N.factorial : ℝ) * (P*P) /
        (T / (64*(1+|v|)))^N) :=
      mul_le_mul (mellinKernel_norm hx v) hD (norm_nonneg _) (Real.exp_pos _).le
    _ = K * (Real.exp (64-16*v^2) * Real.exp U * Real.exp U * (1+|v|)^N) := by
      rw [div_eq_mul_inv _ ((T / (64*(1+|v|)))^N), hscale]
      dsimp only [K, P]
      ring
    _ ≤ _ := by simpa only [K, mul_assoc] using mul_le_mul_of_nonneg_left hg hK

#check hasDerivAt_integral_of_dominated_loc_of_deriv_le
#check integrable_exp_neg_mul_sq
#check MeasureTheory.Integrable.mono'
#check MeasureTheory.norm_integral_le_of_norm_le



end Problem
