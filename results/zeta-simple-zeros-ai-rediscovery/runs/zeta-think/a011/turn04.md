```lean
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
```
