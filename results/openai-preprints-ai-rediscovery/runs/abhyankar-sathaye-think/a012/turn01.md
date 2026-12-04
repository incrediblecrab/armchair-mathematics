```lean
open scoped Polynomial BigOperators

-- Over F ≠ 0, take y = bᵢ/F. Replacing bᵢ by bᵢ - F*x^d preserves
-- its residue modulo F, while the new generator divided by F is y - x^d.
theorem chart_replace_integral_generator
    {A R : Type*} [CommRing A] [CommRing R] [IsDomain R] [Algebra A R]
    (x y : R) (hy : IsIntegral (Algebra.adjoin A ({x} : Set R)) y) :
    ∃ D : ℕ, ∀ d ≥ D, IsIntegral (Algebra.adjoin A ({y - x ^ d} : Set R)) x := by
  classical
  let B := Algebra.adjoin A ({x} : Set R)
  change IsIntegral B y at hy
  obtain ⟨p, hp, hpy⟩ := hy
  let N := p.natDegree
  have htop : p.coeff N = 1 := hp
  have expand : p = ∑ i ∈ Finset.range (N + 1),
      Polynomial.C (p.coeff i) * Polynomial.X ^ i := by
    first
    | exact p.as_sum_range_C_mul_X_pow
    | apply p.as_sum_range_C_mul_X_pow
      omega
    | ext j
      by_cases hj : j < N + 1
      · simp [Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul,
          Polynomial.coeff_X_pow, mul_ite, hj]
      · have hz : p.coeff j = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt (by change N < j; omega)
        simp [Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul,
          Polynomial.coeff_X_pow, mul_ite, hj, hz]
  rw [Finset.sum_range_succ, htop, map_one, one_mul] at expand
  let eb : B[X] →ₐ[B] R := Polynomial.aeval y
  have ebC (a : B) : eb (Polynomial.C a) = (a : R) := eb.commutes a
  have ebX : eb Polynomial.X = y := Polynomial.aeval_X _
  have rel : (∑ i ∈ Finset.range N, (↑(p.coeff i) : R) * y ^ i) + y ^ N = 0 := by
    have H := congrArg eb expand
    simpa only [show eb p = 0 from hpy, map_add, map_sum, map_mul, map_pow, ebC, ebX]
      using H.symm
  have hn : 0 < N := by
    by_contra h
    have hz := Nat.eq_zero_of_not_pos h
    exact (one_ne_zero : (1 : R) ≠ 0) (by simpa [hz] using rel)
  let ea : A[X] →ₐ[A] R := Polynomial.aeval x
  have liftCoeff (i : ℕ) : ∃ f : A[X], ea f = (↑(p.coeff i) : R) := by
    have h := (p.coeff i).property
    change (↑(p.coeff i) : R) ∈ Algebra.adjoin A ({x} : Set R) at h
    rw [Algebra.adjoin_singleton_eq_range_aeval] at h
    exact h
  choose f hf using liftCoeff
  let L := (Finset.range N).sup (fun i => (f i).natDegree)
  refine ⟨L + 1, ?_⟩
  intro d hd
  have hd0 : 0 < d := by omega
  have bound (i : ℕ) (hi : i ∈ Finset.range N) : (f i).natDegree < d := by
    have h : (f i).natDegree ≤ L := Finset.le_sup (f := fun j => (f j).natDegree) hi
    omega
  let S := Algebra.adjoin A ({y - x ^ d} : Set R)
  let s : S := ⟨y - x ^ d, Algebra.subset_adjoin (Set.mem_singleton _)⟩
  let v : S[X] := Polynomial.X ^ d + Polynomial.C s
  have addLow {u w : S[X]} (hu : u.Monic) (hw : w.natDegree < u.natDegree) :
      (u + w).Monic ∧ (u + w).natDegree = u.natDegree := by
    have hc : (u + w).coeff u.natDegree = 1 := by
      rw [Polynomial.coeff_add, Polynomial.coeff_eq_zero_of_natDegree_lt hw, add_zero]
      exact hu
    have hle := Polynomial.natDegree_add_le u w
    rw [max_eq_left hw.le] at hle
    have he := le_antisymm hle (le_of_not_gt fun h =>
      one_ne_zero (hc.symm.trans (Polynomial.coeff_eq_zero_of_natDegree_lt h)))
    refine ⟨?_, he⟩
    change (u + w).coeff (u + w).natDegree = 1
    rwa [he]
  have hvv := addLow (Polynomial.monic_X_pow (R := S) d)
    (show (Polynomial.C s).natDegree < (Polynomial.X ^ d : S[X]).natDegree by
      simpa using hd0)
  have hv : v.Monic := hvv.1
  have hvd : v.natDegree = d := hvv.2.trans (by simp)
  have vpow (i : ℕ) : (v ^ i).natDegree = i * d := by
    simp only [Polynomial.natDegree_pow, hvd, Nat.mul_comm]
  let g (i : ℕ) : S[X] := (f i).map (algebraMap A S) * v ^ i
  have small (i : ℕ) (hi : i ∈ Finset.range N) : (g i).natDegree < N * d := by
    have hm : ((f i).map (algebraMap A S)).natDegree ≤ (f i).natDegree := by
      apply Polynomial.natDegree_map_le
    calc
      (g i).natDegree ≤ ((f i).map (algebraMap A S)).natDegree + (v ^ i).natDegree :=
        Polynomial.natDegree_mul_le
      _ ≤ (f i).natDegree + i * d := Nat.add_le_add hm (vpow i).le
      _ < d + i * d := Nat.add_lt_add_right (bound i hi) _
      _ = (i + 1) * d := by rw [Nat.succ_mul, Nat.add_comm]
      _ ≤ N * d := Nat.mul_le_mul_right d (Finset.mem_range.mp hi)
  have smallSum (t : Finset ℕ) (ht : t ⊆ Finset.range N) :
      (∑ i ∈ t, g i).natDegree < N * d := by
    induction t using Finset.induction_on with
    | empty => simpa using Nat.mul_pos hn hd0
    | @insert i t hi ih =>
      rw [Finset.sum_insert hi]
      exact (Polynomial.natDegree_add_le _ _).trans_lt (max_lt_iff.mpr
        ⟨small i (ht (Finset.mem_insert_self _ _)),
          ih (fun j hj => ht (Finset.mem_insert_of_mem _ hj))⟩)
  let ev : S[X] →ₐ[S] R := Polynomial.aeval x
  have evC (a : S) : ev (Polynomial.C a) = (a : R) := ev.commutes a
  have evX : ev Polynomial.X = x := Polynomial.aeval_X _
  have evv : ev v = y := by
    change ev (Polynomial.X ^ d + Polynomial.C s) = y
    rw [map_add, map_pow, evX, evC]
    change x ^ d + (y - x ^ d) = y
    abel
  have emap (q : A[X]) : ev (q.map (algebraMap A S)) = ea q := by
    induction q using Polynomial.induction_on' with
    | add a b ha hb => simp only [Polynomial.map_add, map_add, ha, hb]
    | monomial j a =>
      have eaC : ea (Polynomial.C a) = algebraMap A R a := ea.commutes a
      have eaX : ea Polynomial.X = x := Polynomial.aeval_X _
      rw [← Polynomial.C_mul_X_pow_eq_monomial]
      simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
        map_mul, map_pow, evC, evX, eaC, eaX] <;> rfl
  change IsIntegral S x
  refine ⟨v ^ N + ∑ i ∈ Finset.range N, g i, (addLow (hv.pow N) ?_).1, ?_⟩
  · rw [vpow]
    exact smallSum _ (fun _ h => h)
  · change ev (v ^ N + ∑ i ∈ Finset.range N, g i) = 0
    rw [map_add, map_pow, evv, map_sum, add_comm]
    simpa only [g, map_mul, emap, hf, map_pow, evv] using rel
```
