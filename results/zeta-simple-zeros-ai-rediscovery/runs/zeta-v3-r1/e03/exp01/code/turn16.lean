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

noncomputable def rectArgFlux (F : ℂ → ℂ) (l r b t : ℝ) : ℝ :=
  ((∫ x in l..r, (F ((x : ℂ) + (b : ℂ) * I)).im) -
   (∫ x in l..r, (F ((x : ℂ) + (t : ℂ) * I)).im)) +
  ((∫ y in b..t, (F ((r : ℂ) + (y : ℂ) * I)).re) -
   (∫ y in b..t, (F ((l : ℂ) + (y : ℂ) * I)).re))

def RectEdgeContinuous (F : ℂ → ℂ) (l r b t : ℝ) : Prop :=
  (∀ y, y = b ∨ y = t → ContinuousOn
    (fun x : ℝ => F ((x : ℂ) + (y : ℂ) * I)) (uIcc l r)) ∧
  (∀ x, x = l ∨ x = r → ContinuousOn
    (fun y : ℝ => F ((x : ℂ) + (y : ℂ) * I)) (uIcc b t))

theorem rectArgFlux_add {F H : ℂ → ℂ} {l r b t : ℝ}
    (hF : RectEdgeContinuous F l r b t) (hH : RectEdgeContinuous H l r b t) :
    rectArgFlux (F + H) l r b t = rectArgFlux F l r b t + rectArgFlux H l r b t := by
  have hh (y : ℝ) (hy : y = b ∨ y = t) :
      (∫ x in l..r, ((F + H) ((x : ℂ) + (y : ℂ) * I)).im) =
      (∫ x in l..r, (F ((x : ℂ) + (y : ℂ) * I)).im) +
      (∫ x in l..r, (H ((x : ℂ) + (y : ℂ) * I)).im) :=
    intervalIntegral.integral_add
      ((continuous_im.comp_continuousOn (hF.1 y hy)).intervalIntegrable _ _)
      ((continuous_im.comp_continuousOn (hH.1 y hy)).intervalIntegrable _ _)
  have hv (x : ℝ) (hx : x = l ∨ x = r) :
      (∫ y in b..t, ((F + H) ((x : ℂ) + (y : ℂ) * I)).re) =
      (∫ y in b..t, (F ((x : ℂ) + (y : ℂ) * I)).re) +
      (∫ y in b..t, (H ((x : ℂ) + (y : ℂ) * I)).re) :=
    intervalIntegral.integral_add
      ((continuous_re.comp_continuousOn (hF.2 x hx)).intervalIntegrable _ _)
      ((continuous_re.comp_continuousOn (hH.2 x hx)).intervalIntegrable _ _)
  unfold rectArgFlux
  rw [hh b (.inl rfl), hh t (.inr rfl), hv r (.inr rfl), hv l (.inl rfl)]
  ring

theorem rectPole_cont {l r b t : ℝ} {p : ℂ}
    (hl : l < p.re) (hr : p.re < r) (hb : b < p.im) (ht : p.im < t) :
    RectEdgeContinuous (fun z => (z - p)⁻¹) l r b t := by
  have hx (x y : ℝ) : ((x : ℂ) + (y : ℂ) * I).re = x := by simp
  have hy (x y : ℝ) : ((x : ℂ) + (y : ℂ) * I).im = y := by simp
  constructor
  · intro y he
    apply ContinuousOn.inv₀ (by fun_prop)
    intro x _
    apply sub_ne_zero.mpr
    intro h
    have H := congrArg Complex.im h
    rw [hy] at H
    rcases he with rfl | rfl <;> linarith
  · intro x he
    apply ContinuousOn.inv₀ (by fun_prop)
    intro y _
    apply sub_ne_zero.mpr
    intro h
    have H := congrArg Complex.re h
    rw [hx] at H
    rcases he with rfl | rfl <;> linarith

theorem vertical_log_flux {Q : ℂ → ℂ} {x b t : ℝ}
    (ha : ∀ y ∈ uIcc b t, AnalyticAt ℂ Q ((x : ℂ) + (y : ℂ) * I))
    (hs : ∀ y ∈ uIcc b t, Q ((x : ℂ) + (y : ℂ) * I) ∈ slitPlane) :
    (∫ y in b..t, (logDeriv Q ((x : ℂ) + (y : ℂ) * I)).re) =
      (Q ((x : ℂ) + (t : ℂ) * I)).arg - (Q ((x : ℂ) + (b : ℂ) * I)).arg := by
  let w (z : ℂ) := (x : ℂ) + z * I
  have hw (z : ℂ) : HasDerivAt w I z := by
    simpa [w] using (((hasDerivAt_id z).mul_const I).const_add (x : ℂ))
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro y hy
    have H := ((((Complex.hasDerivAt_log (hs y hy)).comp _ (ha y hy).differentiableAt.hasDerivAt).comp
      (y : ℂ) (hw y)).const_mul (-I)).real_of_complex
    simpa [Function.comp_def, w, Complex.log_im, logDeriv, div_eq_mul_inv,
      mul_comm, mul_left_comm, mul_assoc] using H
  · apply ContinuousOn.intervalIntegrable
    intro y hy
    have hn : Q (w y) ≠ 0 := by
      intro hz
      have hh := Complex.mem_slitPlane_iff.mp (hs y hy)
      change 0 < (Q (w y)).re ∨ (Q (w y)).im ≠ 0 at hh
      simp [hz] at hh
    have hd : ContinuousAt (fun z => deriv Q z / Q z) (w y) :=
      (ha y hy).deriv.continuousAt.div (ha y hy).continuousAt hn
    have hw' : ContinuousAt (fun v : ℝ => w (v : ℂ)) y :=
      (hw y).continuousAt.comp Complex.continuous_ofReal.continuousAt
    have hcomp : ContinuousAt (fun v : ℝ => deriv Q (w v) / Q (w v)) y := hd.comp hw'
    exact (Complex.continuous_re.continuousAt.comp hcomp).continuousWithinAt



end Problem
