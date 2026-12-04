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

set_option maxHeartbeats 800000 in
theorem selberg_squarefree_divisor_mass_le
    (S : Finset ℕ) (hsq : ∀ n ∈ S, Squarefree n)
    (hdown : ∀ n ∈ S, ∀ k, k ∣ n → k ∈ S) (d : ℕ) :
    (d : ℝ) * (∑ n ∈ S.filter (fun n => d ∣ n), 1 / (n.totient : ℝ)) ≤
      ∑ k ∈ S, 1 / (k.totient : ℝ) := by
  classical
  let R := S.filter (fun n => d ∣ n)
  let P := R ×ˢ d.divisors
  let f (x : ℕ × ℕ) := x.1 / x.2
  let v (k : ℕ) : ℝ := 1 / (k.totient : ℝ)
  have data (x : ℕ × ℕ) (hx : x ∈ P) : x.1 ∈ S ∧ d ∣ x.1 ∧ x.2 ∣ d := by
    obtain ⟨hr, ht⟩ := Finset.mem_product.mp hx
    exact ⟨(Finset.mem_filter.mp hr).1, (Finset.mem_filter.mp hr).2,
      (Nat.mem_divisors.mp ht).1⟩
  have splitx (x : ℕ × ℕ) (hx : x ∈ P) : f x * x.2 = x.1 :=
    Nat.div_mul_cancel (dvd_trans (data x hx).2.2 (data x hx).2.1)
  have fdvd (x : ℕ × ℕ) (hx : x ∈ P) : f x ∣ x.1 :=
    ⟨x.2, (splitx x hx).symm⟩
  have xpos (x : ℕ × ℕ) (hx : x ∈ P) : 0 < x.1 := by
    apply Nat.pos_of_ne_zero
    intro hz
    have hu := hsq x.1 (data x hx).1 2 (by rw [hz]; exact dvd_zero _)
    norm_num [Nat.isUnit_iff] at hu
  have cop (x : ℕ × ℕ) (hx : x ∈ P) : (f x).Coprime x.2 := by
    let g := Nat.gcd (f x) x.2
    have hg : g * g ∣ x.1 := calc
      g * g ∣ f x * x.2 := mul_dvd_mul (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
      _ = x.1 := splitx x hx
    exact Nat.isUnit_iff.mp (hsq x.1 (data x hx).1 g hg)
  have recover (x : ℕ × ℕ) (hx : x ∈ P) : Nat.lcm d (f x) = x.1 := by
    apply Nat.dvd_antisymm
    · exact Nat.lcm_dvd (data x hx).2.1 (fdvd x hx)
    · have h₁ := Nat.dvd_lcm_right d (f x)
      have h₂ := dvd_trans (data x hx).2.2 (Nat.dvd_lcm_left d (f x))
      simpa only [splitx x hx] using (cop x hx).mul_dvd_of_dvd_of_dvd h₁ h₂
  have inj : Set.InjOn f (↑P : Set (ℕ × ℕ)) := by
    intro x hx y hy hxy
    have he : x.1 = y.1 :=
      (recover x hx).symm.trans ((congrArg (Nat.lcm d) hxy).trans (recover y hy))
    apply Prod.ext he
    apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_dvd_of_pos (fdvd y hy) (xpos y hy))
    calc
      f y * x.2 = x.1 := by simpa only [hxy] using splitx x hx
      _ = y.1 := he
      _ = f y * y.2 := (splitx y hy).symm
  have sub : P.image f ⊆ S := by
    intro k hk
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hk
    exact hdown x.1 (data x hx).1 (f x) (fdvd x hx)
  have tot_ne {k : ℕ} (hk : 0 < k) : (k.totient : ℝ) ≠ 0 := by
    have hp : 0 < k.totient := by
      first | exact Nat.totient_pos.mpr hk | exact Nat.totient_pos hk | exact?
    exact_mod_cast hp.ne'
  have weight (x : ℕ × ℕ) (hx : x ∈ P) : (x.2.totient : ℝ) * v x.1 = v (f x) := by
    have ht : x.1.totient = (f x).totient * x.2.totient := calc
      x.1.totient = (f x * x.2).totient := congrArg Nat.totient (splitx x hx).symm
      _ = _ := Nat.totient_mul (cop x hx)
    have ha := tot_ne (Nat.pos_of_dvd_of_pos (fdvd x hx) (xpos x hx))
    have hb := tot_ne (Nat.pos_of_dvd_of_pos
      (dvd_trans (data x hx).2.2 (data x hx).2.1) (xpos x hx))
    simp only [v, ht, Nat.cast_mul]
    field_simp [ha, hb] <;> ring
  have hs : (∑ t ∈ d.divisors, (t.totient : ℝ)) = d := by
    have hn : (∑ t ∈ d.divisors, t.totient) = d := by
      first | exact Nat.sum_totient d | exact Nat.sum_totient | exact?
    exact_mod_cast hn
  change (d : ℝ) * (∑ n ∈ R, v n) ≤ ∑ k ∈ S, v k
  calc
    _ = ∑ n ∈ R, ∑ t ∈ d.divisors, (t.totient : ℝ) * v n := by
      simp only [← Finset.sum_mul, hs, Finset.mul_sum]
    _ = ∑ x ∈ P, (x.2.totient : ℝ) * v x.1 := by
      simp only [P, Finset.sum_product]
    _ = ∑ x ∈ P, v (f x) := Finset.sum_congr rfl weight
    _ = ∑ k ∈ P.image f, v k := by
      rw [Finset.sum_image]
      intro x hx y hy he
      exact inj hx hy he
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg sub (by
      intro k _ _
      dsimp only [v]
      positivity)



end Problem
