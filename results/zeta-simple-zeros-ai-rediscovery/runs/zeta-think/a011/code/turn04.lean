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

/-- The Selberg normalizing mass, indexed by prime supports rather than
squarefree integers, dominates the harmonic sum with leading constant one.
For a fixed support, enlarging the allowed exponent vectors to a box makes
the reciprocal mass factor into finite geometric sums. -/
set_option maxHeartbeats 2000000 in
theorem harmonic_le_selberg_prime_support_mass (M : ℕ) :
    (∑ n ∈ Finset.Icc 1 M, (n : ℝ)⁻¹) ≤
      ∑ s ∈ (Finset.Icc 1 M).image Nat.primeFactors,
        ∏ p ∈ s, ((p : ℝ) - 1)⁻¹ := by
  classical
  let I := Finset.Icc 1 M
  let S := I.image Nat.primeFactors
  have geom (t : ℝ) (ht : 1 < t) (L : ℕ) :
      (∑ j ∈ Finset.range L, (t⁻¹)^(j+1)) ≤ (t-1)⁻¹ := by
    have ht₀ : 0 < t := by linarith
    have hid (l : ℕ) :
        (∑ j ∈ Finset.range l, (t⁻¹)^(j+1)) * (t-1) = 1 - (t⁻¹)^l := by
      induction l with
      | zero => simp
      | succ l ih =>
        rw [Finset.sum_range_succ, add_mul, ih]
        simp only [pow_succ (t⁻¹) l]
        linear_combination (t⁻¹)^l * (inv_mul_cancel₀ ht₀.ne')
    calc
      _ ≤ 1 / (t-1) := (le_div_iff₀ (sub_pos.mpr ht)).2 (by
        rw [hid]
        linarith [pow_nonneg (inv_nonneg.mpr ht₀.le) L])
      _ = _ := one_div _
  have fiber (s : Finset ℕ) (hs : s ∈ S) :
      (∑ n ∈ I.filter (fun n => n.primeFactors = s), (n : ℝ)⁻¹) ≤
        ∏ p ∈ s, ((p : ℝ) - 1)⁻¹ := by
    let A := I.filter (fun n => n.primeFactors = s)
    have hn (n : ↥A) : n.val ≠ 0 ∧ n.val.primeFactors = s := by
      obtain ⟨hi, he⟩ := Finset.mem_filter.mp n.property
      have hpos := (Finset.mem_Icc.mp hi).1
      exact ⟨by omega, he⟩
    have supp (n : ↥A) : n.val.factorization.support = s := by
      calc
        _ = n.val.primeFactors := by first | rfl | solve | simp | exact?
        _ = s := (hn n).2
    have fac (n : ↥A) : (∏ p ∈ s, p ^ n.val.factorization p) = n.val := by
      rw [← supp n]
      change n.val.factorization.prod (fun p k => p ^ k) = n.val
      first | exact Nat.factorization_prod_pow_eq_self (hn n).1 | exact?
    let B := ∑ n ∈ A, ∑ p ∈ s, n.factorization p
    have exponent_le (n : ↥A) (p : ↥s) : n.val.factorization p.val ≤ B := by
      calc
        _ ≤ ∑ q ∈ s, n.val.factorization q :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) p.property
        _ ≤ B := Finset.single_le_sum
          (f := fun k : ℕ => ∑ q ∈ s, k.factorization q)
          (fun _ _ => Nat.zero_le _) n.property
    let e (n : ↥A) (p : ↥s) : Fin (B+1) :=
      ⟨n.val.factorization p.val - 1, by have := exponent_le n p; omega⟩
    have es (n : ↥A) (p : ↥s) : (e n p).val + 1 = n.val.factorization p.val := by
      have hm : p.val ∈ n.val.factorization.support := by rw [supp n]; exact p.property
      have hp := Finsupp.mem_support_iff.mp hm
      change n.val.factorization p.val - 1 + 1 = _
      omega
    let decode (v : ↥s → Fin (B+1)) := ∏ p : ↥s, p.val ^ ((v p).val + 1)
    have dec (n : ↥A) : decode (e n) = n.val := by
      calc
        _ = ∏ p : ↥s, p.val ^ n.val.factorization p.val := by simp only [decode, es]
        _ = ∏ p ∈ s, p ^ n.val.factorization p := by
          first | exact Finset.prod_coe_sort _ _ | solve | simp | exact?
        _ = _ := fac n
    have einj : Function.Injective e := by
      intro i j hij
      exact Subtype.ext (by simpa only [dec] using congrArg decode hij)
    let mass (v : ↥s → Fin (B+1)) : ℝ :=
      ∏ p : ↥s, ((p.val : ℝ)⁻¹)^((v p).val+1)
    have hm (n : ↥A) : (n.val : ℝ)⁻¹ = mass (e n) := by
      calc
        _ = ((decode (e n) : ℕ) : ℝ)⁻¹ := by rw [dec n]
        _ = _ := by simp [decode, mass, inv_pow, Finset.prod_inv_distrib]
    have primeS (p : ↥s) : Nat.Prime p.val := by
      obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hs
      have hp : p.val ∈ k.primeFactors := hk ▸ p.property
      first | exact Nat.prime_of_mem_primeFactors hp | exact (Nat.mem_primeFactors.mp hp).1
    change (∑ n ∈ A, (n : ℝ)⁻¹) ≤ _
    calc
      _ = ∑ n : ↥A, (n.val : ℝ)⁻¹ := by
        symm
        first | exact Finset.sum_coe_sort _ _ | solve | simp | exact?
      _ = ∑ n : ↥A, mass (e n) := Finset.sum_congr rfl fun n _ => hm n
      _ = ∑ v ∈ Finset.univ.image e, mass v := by
        rw [Finset.sum_image (fun _ _ _ _ h => einj h)]
      _ ≤ ∑ v : ↥s → Fin (B+1), mass v := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        intro v _ _
        exact Finset.prod_nonneg fun p _ => pow_nonneg (by positivity) _
      _ = ∏ p : ↥s, ∑ j : Fin (B+1), ((p.val : ℝ)⁻¹)^(j.val+1) := by
        dsimp only [mass]
        first
        | solve | simp [Fintype.prod_sum]
        | solve | simp [Finset.prod_univ_sum]
        | exact?
      _ ≤ ∏ p : ↥s, ((p.val : ℝ)-1)⁻¹ := by
        apply Finset.prod_le_prod
        · intro p _
          exact Finset.sum_nonneg fun j _ => pow_nonneg (by positivity) _
        · intro p _
          calc
            _ = ∑ j ∈ Finset.range (B+1), ((p.val : ℝ)⁻¹)^(j+1) := by
              first | exact Fin.sum_univ_eq_sum_range _ _ | rw [Fin.sum_univ_eq_sum_range]
            _ ≤ _ := geom _ (by exact_mod_cast (primeS p).one_lt) _
      _ = _ := by first | exact Finset.prod_coe_sort _ _ | solve | simp | exact?
  change (∑ n ∈ I, (n : ℝ)⁻¹) ≤ ∑ s ∈ S, ∏ p ∈ s, ((p : ℝ)-1)⁻¹
  calc
    _ = ∑ s ∈ S, ∑ n ∈ I.filter (fun n => n.primeFactors = s), (n : ℝ)⁻¹ := by
      symm
      simp only [Finset.sum_filter]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro n hn
      have hs : n.primeFactors ∈ S := Finset.mem_image_of_mem _ hn
      simp [hs]
    _ ≤ _ := Finset.sum_le_sum fiber



end Problem
