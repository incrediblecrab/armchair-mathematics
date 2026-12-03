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

private theorem ordered_log_gap {a b X : ℝ} (ha : 1 ≤ a) (hab : a + 1 ≤ b)
    (hX : 0 ≤ X) (hp : a * b ≤ X ^ 2) :
    1 / (2 * X) ≤ Real.log b - Real.log a := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have haX : a ≤ X := by
    by_contra! h
    nlinarith [mul_pos (sub_pos.mpr h) (show 0 < a + X by linarith),
      mul_nonneg ha0.le (show 0 ≤ b - a by linarith)]
  have hfrac : 1 / (2 * X) ≤ (b - a) / b := by
    apply (div_le_div_iff₀ (by linarith : 0 < 2 * X) hb0).2
    nlinarith [mul_nonneg (show 0 ≤ 2 * X - 1 by linarith)
      (show 0 ≤ b - a - 1 by linarith)]
  have hid : (b - a) / b = 1 - a / b := by
    field_simp <;> ring
  have hlog := Real.log_le_sub_one_of_pos (div_pos ha0 hb0)
  rw [Real.log_div ha0.ne' hb0.ne'] at hlog
  rw [hid] at hfrac
  linarith

theorem integer_product_log_gap {a b : ℕ} {X : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hne : a ≠ b) (hX : 0 ≤ X)
    (hp : (a : ℝ) * (b : ℝ) ≤ X ^ 2) :
    1 / (2 * X) ≤ |Real.log ((a : ℝ) / (b : ℝ))| := by
  have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast (show 1 ≤ a by omega)
  have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (show 1 ≤ b by omega)
  rw [Real.log_div (by positivity) (by positivity)]
  rcases lt_or_gt_of_ne hne with hab | hba
  · have hstep : (a : ℝ) + 1 ≤ (b : ℝ) := by
      exact_mod_cast (show a + 1 ≤ b by omega)
    exact (ordered_log_gap ha1 hstep hX hp).trans
      (by simpa only [neg_sub] using neg_le_abs (Real.log (a : ℝ) - Real.log (b : ℝ)))
  · have hstep : (b : ℝ) + 1 ≤ (a : ℝ) := by
      exact_mod_cast (show b + 1 ≤ a by omega)
    exact (ordered_log_gap hb1 hstep hX (by simpa only [mul_comm] using hp)).trans
      (le_abs_self _)

theorem truncated_twist_phase_separation {T : ℝ} (hT : 0 < T) {h k m n : ℕ}
    (hh0 : 0 < h) (hk0 : 0 < k) (hm0 : 0 < m) (hn0 : 0 < n)
    (hh : (h : ℝ) ≤ T ^ (2 / 9 : ℝ)) (hk : (k : ℝ) ≤ T ^ (2 / 9 : ℝ))
    (hmn : (m : ℝ) * (n : ℝ) ≤ T ^ (19 / 18 : ℝ)) (hoff : h * m ≠ k * n) :
    T ^ (1 / 4 : ℝ) / 2 ≤
      T * |Real.log (((h * m : ℕ) : ℝ) / ((k * n : ℕ) : ℝ))| := by
  have hscale : T ^ (2 / 9 : ℝ) * T ^ (2 / 9 : ℝ) * T ^ (19 / 18 : ℝ) =
      (T ^ (3 / 4 : ℝ)) ^ 2 := by
    rw [← Real.rpow_add hT, ← Real.rpow_add hT, sq, ← Real.rpow_add hT]
    norm_num
  have hp : ((h * m : ℕ) : ℝ) * ((k * n : ℕ) : ℝ) ≤ (T ^ (3 / 4 : ℝ)) ^ 2 := by
    push_cast
    calc
      _ = ((h : ℝ) * (k : ℝ)) * ((m : ℝ) * (n : ℝ)) := by ring
      _ ≤ T ^ (2 / 9 : ℝ) * T ^ (2 / 9 : ℝ) * T ^ (19 / 18 : ℝ) :=
        mul_le_mul (mul_le_mul hh hk (by positivity) (by positivity)) hmn
          (by positivity) (by positivity)
      _ = _ := hscale
  have hgap := integer_product_log_gap (Nat.mul_pos hh0 hm0) (Nat.mul_pos hk0 hn0)
    hoff (Real.rpow_nonneg hT.le _) hp
  have hquarter : T ^ (1 / 4 : ℝ) * T ^ (3 / 4 : ℝ) = T := by
    rw [← Real.rpow_add hT]
    norm_num
  have hX : 0 < T ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos hT _
  calc
    T ^ (1 / 4 : ℝ) / 2 = T * (1 / (2 * T ^ (3 / 4 : ℝ))) := by
      field_simp <;> nlinarith [hquarter]
    _ ≤ _ := mul_le_mul_of_nonneg_left hgap hT.le



end Problem
