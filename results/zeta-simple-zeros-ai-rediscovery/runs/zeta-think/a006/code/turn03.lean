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

-- library carried over from zeta-v3-r1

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

open scoped BigOperators

theorem dirichlet_log_frequency_row_bound {N : ℕ} (i : Fin N) :
    (∑ j : Fin N, |Real.log ((i.val : ℝ) + 1) - Real.log ((j.val : ℝ) + 1)|⁻¹) ≤
      2 * (N : ℝ) * (1 + Real.log (N : ℝ)) := by
  classical
  have hlog {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
      b - a ≤ (Real.log b - Real.log a) * b := by
    have h := Real.log_le_sub_one_of_pos (div_pos ha hb)
    rw [Real.log_div ha.ne' hb.ne'] at h
    have hm := (le_div_iff₀ hb).mp
      (show Real.log a - Real.log b + 1 ≤ a / b by linarith only [h])
    nlinarith only [hm]
  have harm (m : ℕ) :
      (∑ k ∈ Finset.range (m + 1), (k : ℝ)⁻¹) ≤ 1 + Real.log (m : ℝ) := by
    induction m with
    | zero => norm_num [Finset.sum_range_succ]
    | succ m ih =>
      rw [Finset.sum_range_succ, Nat.cast_succ]
      by_cases hm : m = 0
      · subst m
        norm_num [Finset.sum_range_succ]
      have hp : 0 < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm
      have hq : 0 < (m : ℝ) + 1 := by linarith
      have hstep : ((m : ℝ) + 1)⁻¹ ≤ Real.log ((m : ℝ) + 1) - Real.log (m : ℝ) := by
        rw [inv_eq_one_div, div_le_iff₀ hq]
        linarith only [hlog hp hq]
      linarith only [ih, hstep]
  let L (n : ℕ) : ℝ := Real.log ((n : ℝ) + 1)
  let W (k : ℕ) : ℝ := (N : ℝ) * (k : ℝ)⁻¹
  have gap {x y : ℕ} (hxy : x ≤ y) (hy : y < N) :
      |L y - L x|⁻¹ ≤ W (y - x) := by
    rcases eq_or_lt_of_le hxy with he | hl
    · subst y
      simp [W]
    have hl' : (x : ℝ) < (y : ℝ) := by exact_mod_cast hl
    have hy' : (y : ℝ) + 1 ≤ (N : ℝ) := by
      exact_mod_cast (show y + 1 ≤ N by omega)
    have hxpos : 0 < (x : ℝ) + 1 := by positivity
    have hypos : 0 < (y : ℝ) + 1 := by positivity
    have hp : 0 < L y - L x :=
      sub_pos.mpr (Real.log_lt_log hxpos (by linarith only [hl']))
    have hg : (y : ℝ) - x ≤ (L y - L x) * ((y : ℝ) + 1) := by
      dsimp only [L]
      linarith only [hlog hxpos hypos]
    dsimp only [W]
    rw [abs_of_pos hp, Nat.cast_sub hl.le, ← div_eq_mul_inv, inv_eq_one_div,
      div_le_div_iff₀ hp (sub_pos.mpr hl'), one_mul]
    exact hg.trans (by simpa only [mul_comm (N : ℝ)] using
      mul_le_mul_of_nonneg_left hy' hp.le)
  let f (j : Fin N) : ℝ := |L i.val - L j.val|⁻¹
  have hside (s : Finset (Fin N)) (g : Fin N → ℕ)
      (hinj : ∀ j ∈ s, ∀ k ∈ s, g j = g k → j = k)
      (hrange : ∀ j ∈ s, g j ≤ N) (hb : ∀ j ∈ s, f j ≤ W (g j)) :
      (∑ j ∈ s, f j) ≤ (N : ℝ) * (1 + Real.log (N : ℝ)) := calc
    _ ≤ ∑ j ∈ s, W (g j) := Finset.sum_le_sum hb
    _ = ∑ k ∈ s.image g, W k := by rw [Finset.sum_image hinj]
    _ ≤ ∑ k ∈ Finset.range (N + 1), W k := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro k hk
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hrange j hj))
      · intro k _ _
        dsimp only [W]
        positivity
    _ = (N : ℝ) * ∑ k ∈ Finset.range (N + 1), (k : ℝ)⁻¹ := by
      simp only [W, Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (harm N) (Nat.cast_nonneg _)
  let s := Finset.univ.filter (fun j : Fin N => j.val < i.val)
  let r := Finset.univ.filter (fun j : Fin N => ¬ j.val < i.val)
  have hs {j : Fin N} (hj : j ∈ s) : j.val < i.val := (Finset.mem_filter.mp hj).2
  have hr {j : Fin N} (hj : j ∈ r) : i.val ≤ j.val :=
    le_of_not_gt (Finset.mem_filter.mp hj).2
  have hleft : (∑ j ∈ s, f j) ≤ (N : ℝ) * (1 + Real.log (N : ℝ)) := by
    apply hside s (fun j => i.val - j.val)
    · intro j hj k hk he
      have hj' := hs hj
      have hk' := hs hk
      change i.val - j.val = i.val - k.val at he
      apply Fin.ext
      omega
    · intro j _
      exact (Nat.sub_le _ _).trans i.isLt.le
    · intro j hj
      exact gap (hs hj).le i.isLt
  have hright : (∑ j ∈ r, f j) ≤ (N : ℝ) * (1 + Real.log (N : ℝ)) := by
    apply hside r (fun j => j.val - i.val)
    · intro j hj k hk he
      have hj' := hr hj
      have hk' := hr hk
      change j.val - i.val = k.val - i.val at he
      apply Fin.ext
      omega
    · intro j _
      exact (Nat.sub_le _ _).trans j.isLt.le
    · intro j hj
      dsimp only [f]
      rw [abs_sub_comm]
      exact gap (hr hj) j.isLt
  have hpart : (∑ j ∈ s, f j) + (∑ j ∈ r, f j) = ∑ j, f j := by
    apply Finset.sum_filter_add_sum_filter_not
  change (∑ j, f j) ≤ _
  rw [← hpart]
  linarith only [hleft, hright]



end Problem
