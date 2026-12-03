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

theorem homotopy_order_at_zero {f : ℂ → ℂ} {z u : ℂ} {m : ℕ}
    (hf : AnalyticAt ℂ f z) (hu : u ≠ 0)
    (hm : analyticOrderAt f z = ↑(m + 1)) :
    analyticOrderAt (fun w => f w + u * deriv f w) z = ↑m := by
  have hud : AnalyticAt ℂ (fun w => u * deriv f w) z :=
    analyticAt_const.mul hf.deriv
  have hG : AnalyticAt ℂ (fun w => f w + u * deriv f w) z := hf.add hud
  obtain ⟨hlow, htop⟩ := (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero hf).mp hm
  have hjet (k : ℕ) :
      iteratedDeriv k (fun w => f w + u * deriv f w) z =
        iteratedDeriv k f z + u * iteratedDeriv (k + 1) f z := by
    rw [iteratedDeriv_fun_add hf.contDiffAt hud.contDiffAt,
      iteratedDeriv_const_mul u hf.deriv.contDiffAt, iteratedDeriv_succ']
  apply (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero hG).mpr
  constructor
  · intro k hk
    rw [hjet, hlow k (by omega), hlow (k + 1) (by omega), mul_zero, add_zero]
  · rw [hjet, hlow m (by omega), zero_add]
    exact mul_ne_zero hu htop

theorem homotopy_line_components {f : ℂ → ℂ}
    (ha : Differentiable ℂ f)
    (hconj : ∀ w, f ((starRingEnd ℂ) w) = (starRingEnd ℂ) (f w))
    (hsym : ∀ w, f (1 - w) = f w) {s : ℂ} (hs : s.re = 1 / 2) :
    (f s).im = 0 ∧ (deriv f s).re = 0 := by
  have href : 1 - s = (starRingEnd ℂ) s := by
    apply Complex.ext
    · simp; linarith
    · simp
  have hreal : (starRingEnd ℂ) (f s) = f s := by
    rw [← hconj, ← href, hsym]
  have hc : deriv f ((starRingEnd ℂ) s) = (starRingEnd ℂ) (deriv f s) := by
    simpa [Function.comp_def, hconj] using (ha s).hasDerivAt.conj_conj.deriv
  have hinner : HasDerivAt (fun w : ℂ => 1 - w) (-1) s := by
    simpa using (hasDerivAt_id s).const_sub (1 : ℂ)
  have hd : deriv f s = -deriv f (1 - s) := by
    simpa [Function.comp_def, hsym] using
      (((ha (1 - s)).hasDerivAt.comp s hinner).deriv)
  rw [href, hc] at hd
  have hi := congrArg Complex.im hreal
  have hr := congrArg Complex.re hd
  simp at hi hr
  constructor <;> linarith

theorem homotopy_line_zero_iff {f : ℂ → ℂ} {s : ℂ} {u : ℝ} (hu : 0 < u)
    (hv : (f s).im = 0) (hd : (deriv f s).re = 0) :
    f s + (u : ℂ) * deriv f s = 0 ↔ f s = 0 ∧ deriv f s = 0 := by
  constructor
  · intro h
    have hr := congrArg Complex.re h
    have hi := congrArg Complex.im h
    simp [Complex.mul_re, hd] at hr
    simp [Complex.mul_im, hv, hu.ne'] at hi
    exact ⟨Complex.ext hr (by simpa using hv), Complex.ext (by simpa using hd) hi⟩
  · rintro ⟨hv', hd'⟩
    simp [hv', hd']



end Problem
