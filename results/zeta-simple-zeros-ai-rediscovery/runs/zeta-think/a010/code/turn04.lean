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

set_option maxHeartbeats 1600000 in
theorem selberg_log_mass_transport (M : ℕ) (F : ℕ → ℝ) :
    (∑ n ∈ (Finset.Icc 1 M).filter Squarefree,
      Real.log (n : ℝ) * F n / (n.totient : ℝ)) =
    ∑ r ∈ (Finset.Icc 1 M).filter Squarefree,
      (∑ p ∈ ((Finset.Icc 1 (M / r)).filter Nat.Prime).filter (fun p => ¬ p ∣ r),
        (Real.log (p : ℝ) / ((p : ℝ) - 1)) * F (r * p)) / (r.totient : ℝ) := by
  classical
  let S := (Finset.Icc 1 M).filter Squarefree
  let P := (Finset.Icc 1 M).filter Nat.Prime
  let B (r : ℕ) :=
    ((Finset.Icc 1 (M / r)).filter Nat.Prime).filter (fun p => ¬ p ∣ r)
  let L (n p : ℕ) := Real.log (p : ℝ) * F n / (n.totient : ℝ)
  let R (r p : ℕ) :=
    (Real.log (p : ℝ) / ((p : ℝ) - 1)) * F (r * p) / (r.totient : ℝ)
  have smem {n : ℕ} : n ∈ S ↔ 1 ≤ n ∧ n ≤ M ∧ Squarefree n := by
    simp [S, and_assoc]
  have pmem {p : ℕ} : p ∈ P ↔ 1 ≤ p ∧ p ≤ M ∧ p.Prime := by
    simp [P, and_assoc]
  have bmem {r p : ℕ} :
      p ∈ B r ↔ 1 ≤ p ∧ p ≤ M / r ∧ p.Prime ∧ ¬ p ∣ r := by
    simp [B, and_assoc]
  have logrow {n : ℕ} (hn : n ∈ S) :
      Real.log (n : ℝ) = ∑ p ∈ n.primeFactors, Real.log (p : ℝ) := by
    have hsf := (smem.mp hn).2.2
    have hprod : (∏ p ∈ n.primeFactors, p) = n := by
      first
      | exact Nat.prod_primeFactors_of_squarefree hsf
      | exact hsf.prod_primeFactors
      | exact?
    calc
      Real.log (n : ℝ) = Real.log (∏ p ∈ n.primeFactors, (p : ℝ)) := by
        apply congrArg Real.log
        have castProduct (A : Finset ℕ) :
            ((∏ q ∈ A, q : ℕ) : ℝ) = ∏ q ∈ A, (q : ℝ) := by
          induction A using Finset.induction_on with
          | empty => simp
          | insert a A ha ih => simp only [Finset.prod_insert ha, Nat.cast_mul, ih]
        exact (congrArg (fun k : ℕ => (k : ℝ)) hprod.symm).trans (castProduct _)
      _ = _ := by
        apply Real.log_prod
        intro p hp
        exact_mod_cast (Nat.mem_primeFactors.mp hp).1.ne_zero
  have leftRow {n : ℕ} (hn : n ∈ S) :
      Real.log (n : ℝ) * F n / (n.totient : ℝ) =
        ∑ p ∈ P, if p ∣ n then L n p else 0 := by
    obtain ⟨hn1, hnM, _⟩ := smem.mp hn
    have he : P.filter (fun p => p ∣ n) = n.primeFactors := by
      ext p
      constructor
      · intro hp
        obtain ⟨hP, hd⟩ := Finset.mem_filter.mp hp
        exact Nat.mem_primeFactors.mpr ⟨(pmem.mp hP).2.2, hd, by omega⟩
      · intro hp
        obtain ⟨hpr, hd, _⟩ := Nat.mem_primeFactors.mp hp
        exact Finset.mem_filter.mpr
          ⟨pmem.mpr ⟨hpr.one_le, (Nat.le_of_dvd hn1 hd).trans hnM, hpr⟩, hd⟩
    rw [← Finset.sum_filter, he, logrow hn]
    simp only [L, Finset.sum_mul, Finset.sum_div]
  have column {p : ℕ} (hp : p ∈ P) :
      (∑ n ∈ S, if p ∣ n then L n p else 0) =
        ∑ r ∈ S, if p ∈ B r then R r p else 0 := by
    have hpr := (pmem.mp hp).2.2
    have hinj : Function.Injective (fun r : ℕ => r * p) := by
      intro a b h
      exact Nat.eq_of_mul_eq_mul_right hpr.pos h
    have cop {r : ℕ} (hd : ¬ p ∣ r) : r.Coprime p :=
      (hpr.coprime_iff_not_dvd.mpr hd).symm
    have notdvd {r : ℕ} (hs : Squarefree (r * p)) : ¬ p ∣ r := by
      intro hd
      have hpp : p * p ∣ r * p := by
        obtain ⟨k, rfl⟩ := hd
        exact ⟨k, by ring⟩
      have hu : IsUnit p := hs p hpp
      exact hpr.ne_one (by simpa using hu)
    have sfmul {r : ℕ} (hs : Squarefree r) (hd : ¬ p ∣ r) : Squarefree (r * p) := by
      have hc := cop hd
      have hs' : Squarefree p := by
        first | exact hpr.squarefree | exact hpr.prime.squarefree | exact?
      first
      | exact (Nat.squarefree_mul hc).mpr ⟨hs, hs'⟩
      | exact Nat.squarefree_mul.mpr ⟨hc, hs, hs'⟩
      | exact squarefree_mul.mpr ⟨hc.isRelPrime, hs, hs'⟩
      | exact (squarefree_mul hc.isRelPrime).mpr ⟨hs, hs'⟩
      | intro d hdd
        by_cases hpd : p ∣ d
        · have hh : p * p ∣ r * p := (Nat.mul_dvd_mul hpd hpd).trans hdd
          have h : p ∣ r := by
            first
            | exact Nat.dvd_of_mul_dvd_mul_right hpr.pos hh
            | simpa [Nat.mul_dvd_mul_iff_right hpr.pos] using hh
            | obtain ⟨k, hk⟩ := hh
              exact ⟨k, hinj (by simpa [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hk)⟩
          exact (hd h).elim
        · have hc' : (d * d).Coprime p :=
            (hpr.coprime_iff_not_dvd.mpr (fun h => (hpr.dvd_mul.mp h).elim hpd hpd)).symm
          apply hs d
          first | exact hc'.dvd_of_dvd_mul_right hdd | exact?
    have himage :
        (S.filter (fun r => p ∈ B r)).image (fun r : ℕ => r * p) =
          S.filter (fun n => p ∣ n) := by
      ext n
      constructor
      · intro hn
        obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hn
        obtain ⟨hrs, hpb⟩ := Finset.mem_filter.mp hr
        obtain ⟨hr1, _, hsr⟩ := smem.mp hrs
        obtain ⟨_, hb, _, hnd⟩ := bmem.mp hpb
        have hM : r * p ≤ M := by
          simpa only [Nat.mul_comm] using (Nat.le_div_iff_mul_le hr1).mp hb
        exact Finset.mem_filter.mpr
          ⟨smem.mpr ⟨Nat.mul_pos hr1 hpr.pos, hM, sfmul hsr hnd⟩, by simp⟩
      · intro hn
        obtain ⟨hns, hd⟩ := Finset.mem_filter.mp hn
        obtain ⟨r, he⟩ := hd
        have he' : n = r * p := he.trans (Nat.mul_comm p r)
        rw [he'] at hns ⊢
        obtain ⟨hn1, hnM, hnsf⟩ := smem.mp hns
        have hr1 : 0 < r := by
          by_contra! h
          have hz : r = 0 := by omega
          simp [hz] at hn1
        have hrd : r ∣ r * p := by simp
        have hrsf : Squarefree r := fun d hdd => hnsf d (hdd.trans hrd)
        have hrM := (Nat.le_of_dvd hn1 hrd).trans hnM
        have hb : p ≤ M / r := (Nat.le_div_iff_mul_le hr1).mpr
          (by simpa only [Nat.mul_comm] using hnM)
        exact Finset.mem_image.mpr ⟨r, Finset.mem_filter.mpr
          ⟨smem.mpr ⟨hr1, hrM, hrsf⟩, bmem.mpr ⟨hpr.one_le, hb, hpr, notdvd hnsf⟩⟩, rfl⟩
    rw [← Finset.sum_filter, ← Finset.sum_filter, ← himage, Finset.sum_image]
    · apply Finset.sum_congr rfl
      intro r hr
      have hnd := (bmem.mp (Finset.mem_filter.mp hr).2).2.2.2
      have he : ((r * p).totient : ℝ) = (r.totient : ℝ) * ((p : ℝ) - 1) := by
        rw [Nat.totient_mul (cop hnd), Nat.totient_prime hpr, Nat.cast_mul,
          Nat.cast_sub hpr.one_le, Nat.cast_one]
      change Real.log (p : ℝ) * F (r * p) / ((r * p).totient : ℝ) =
        (Real.log (p : ℝ) / ((p : ℝ) - 1)) * F (r * p) / (r.totient : ℝ)
      rw [he]
      first
      | rw [← div_div]; ring
      | simp [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]
    · exact fun a _ b _ hab => hinj hab
  have rightRow (r : ℕ) :
      (∑ p ∈ P, if p ∈ B r then R r p else 0) =
        (∑ p ∈ B r, (Real.log (p : ℝ) / ((p : ℝ) - 1)) * F (r * p)) /
          (r.totient : ℝ) := by
    have he : P.filter (fun p => p ∈ B r) = B r := by
      ext p
      simp only [Finset.mem_filter]
      refine ⟨And.right, fun h => ⟨?_, h⟩⟩
      obtain ⟨hp1, hb, hpr, _⟩ := bmem.mp h
      exact pmem.mpr ⟨hp1, hb.trans (Nat.div_le_self M r), hpr⟩
    rw [← Finset.sum_filter, he, Finset.sum_div]
  calc
    _ = ∑ n ∈ S, ∑ p ∈ P, if p ∣ n then L n p else 0 :=
      Finset.sum_congr rfl fun _ hn => leftRow hn
    _ = ∑ p ∈ P, ∑ n ∈ S, if p ∣ n then L n p else 0 := Finset.sum_comm
    _ = ∑ p ∈ P, ∑ r ∈ S, if p ∈ B r then R r p else 0 :=
      Finset.sum_congr rfl fun _ hp => column hp
    _ = ∑ r ∈ S, ∑ p ∈ P, if p ∈ B r then R r p else 0 := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun r _ => rightRow r



end Problem
