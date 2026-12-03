import Mathlib

namespace Problem

def IsCoordinate (n : ℕ) (F : MvPolynomial (Fin n) ℂ) : Prop :=
  ∃ (φ : MvPolynomial (Fin n) ℂ ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ) (i : Fin n), φ (MvPolynomial.X i) = F

def QuotientIsPolynomialRing (n : ℕ) (F : MvPolynomial (Fin n) ℂ) : Prop :=
  Nonempty ((MvPolynomial (Fin n) ℂ ⧸ Ideal.span {F}) ≃ₐ[ℂ] MvPolynomial (Fin (n - 1)) ℂ)

def P : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ F : MvPolynomial (Fin n) ℂ, QuotientIsPolynomialRing n F → IsCoordinate n F


open Polynomial

abbrev CalRing := MvPolynomial (Fin 3) ℂ
abbrev CalBase := MvPolynomial (Fin 2) ℂ

noncomputable def calW (m : ℕ) : CalRing :=
  MvPolynomial.X 2 + MvPolynomial.X 0 ^ m

noncomputable def calV (m : ℕ) : CalRing :=
  MvPolynomial.X 1 + calW m ^ m

noncomputable def calF (m : ℕ) : CalRing :=
  MvPolynomial.X 0 + calV m ^ m

def calBounds (F : CalRing) : Set ℕ :=
  {b | ∃ (φ : CalRing ≃ₐ[ℂ] CalRing) (i : Fin 3),
    φ (MvPolynomial.X i) = F ∧
    ∀ j : Fin 3, MvPolynomial.degreeOf i (φ.symm (MvPolynomial.X j)) ≤ b}

noncomputable def calTo (m : ℕ) : CalRing →ₐ[ℂ] CalRing :=
  MvPolynomial.aeval ![calW m, calV m, calF m]

noncomputable def calFrom (m : ℕ) : CalRing →ₐ[ℂ] CalRing :=
  let x : CalRing := MvPolynomial.X 2 - MvPolynomial.X 1 ^ m
  MvPolynomial.aeval
    ![x, MvPolynomial.X 1 - MvPolynomial.X 0 ^ m, MvPolynomial.X 0 - x ^ m]

theorem calTo_from (m : ℕ) :
    (calTo m).comp (calFrom m) = AlgHom.id ℂ CalRing := by
  ext i
  fin_cases i <;> simp [calFrom, calTo, calF, calV, calW]

theorem calFrom_to (m : ℕ) :
    (calFrom m).comp (calTo m) = AlgHom.id ℂ CalRing := by
  ext i
  fin_cases i <;> simp [calFrom, calTo, calF, calV, calW]

noncomputable def calEquiv (m : ℕ) : CalRing ≃ₐ[ℂ] CalRing :=
  AlgEquiv.ofAlgHom (calTo m) (calFrom m) (calTo_from m) (calFrom_to m)

theorem calPowBound (i : Fin 3) (p : CalRing) (k : ℕ) :
    MvPolynomial.degreeOf i (p ^ k) ≤ k * MvPolynomial.degreeOf i p := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.succ_mul]
    apply le_trans (MvPolynomial.degreeOf_mul_le ..)
    exact Nat.add_le_add_right ih _

theorem calAttainedUpper (m : ℕ) (hm : 1 ≤ m) : m ∈ calBounds (calF m) := by
  refine ⟨calEquiv m, 2, ?_, ?_⟩
  · change calTo m (MvPolynomial.X 2) = calF m
    simp [calTo]
  intro j
  let x : CalRing := MvPolynomial.X 2 - MvPolynomial.X 1 ^ m
  have h0 : MvPolynomial.degreeOf 2 (MvPolynomial.X 0 : CalRing) = 0 := by
    rw [MvPolynomial.degreeOf_X]; decide
  have h1 : MvPolynomial.degreeOf 2 (MvPolynomial.X 1 : CalRing) = 0 := by
    rw [MvPolynomial.degreeOf_X]; decide
  have ht : MvPolynomial.degreeOf 2 (MvPolynomial.X 2 : CalRing) = 1 := by simp
  have h0m : MvPolynomial.degreeOf 2 ((MvPolynomial.X 0 : CalRing) ^ m) ≤ 0 := by
    simpa only [h0, Nat.mul_zero] using calPowBound 2 (MvPolynomial.X 0) m
  have h1m : MvPolynomial.degreeOf 2 ((MvPolynomial.X 1 : CalRing) ^ m) ≤ 0 := by
    simpa only [h1, Nat.mul_zero] using calPowBound 2 (MvPolynomial.X 1) m
  have hx : MvPolynomial.degreeOf 2 x ≤ 1 :=
    (MvPolynomial.degreeOf_sub_le 2 _ _).trans (max_le ht.le (h1m.trans (by decide)))
  have hxm : MvPolynomial.degreeOf 2 (x ^ m) ≤ m := by
    apply (calPowBound 2 x m).trans
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left m hx
  change MvPolynomial.degreeOf 2 (calFrom m (MvPolynomial.X j)) ≤ m
  rw [calFrom, MvPolynomial.aeval_X]
  fin_cases j
  · exact hx.trans hm
  · exact (MvPolynomial.degreeOf_sub_le 2 _ _).trans
      (max_le (h1.le.trans (Nat.zero_le m)) (h0m.trans (Nat.zero_le m)))
  · exact (MvPolynomial.degreeOf_sub_le 2 _ _).trans
      (max_le (h0.le.trans (Nat.zero_le m)) hxm)

noncomputable def calSlice (i : Fin 3) : CalRing →ₐ[ℂ] Polynomial ℂ :=
  MvPolynomial.aeval (fun j => if j = i then X else 1)

theorem calSliceDegree (i : Fin 3) (p : CalRing) :
    (calSlice i p).natDegree ≤ MvPolynomial.degreeOf i p := by
  classical
  conv_lhs => rw [p.as_sum, map_sum]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro d hd
  rw [calSlice, MvPolynomial.aeval_monomial]
  have hp : d.prod (fun j k => (if j = i then (X : Polynomial ℂ) else 1) ^ k) =
      X ^ d i := by
    unfold Finsupp.prod
    rw [Finset.prod_eq_single i]
    · simp
    · intro j _ hji
      simp [hji]
    · intro hi
      have hdi : d i = 0 := by
        simpa only [Finsupp.mem_support_iff, not_not] using hi
      simp [hdi]
  rw [hp]
  exact (natDegree_C_mul_le _ _).trans
    ((natDegree_X_pow (R := ℂ) _).le.trans (MvPolynomial.le_degreeOf_of_mem_support i hd))

theorem calSectionDegrees (m : ℕ) (hm : 2 ≤ m) (x y z : Polynomial ℂ)
    (hs : x + (y + (z + x ^ m) ^ m) ^ m = X)
    (hx : x.natDegree < m) (hz : z.natDegree < m) :
    x.natDegree = 1 ∧ y.natDegree = m * m := by
  let w := z + x ^ m
  let v := y + w ^ m
  have he : x + v ^ m = X := hs
  have he' : v ^ m = X - x := by rw [← he]; ring
  have hsmall : (v ^ m).natDegree < m := by
    rw [he']
    apply lt_of_le_of_lt (natDegree_sub_le _ _)
    apply max_lt_iff.mpr
    exact ⟨by rw [natDegree_X]; omega, hx⟩
  have hv : v.natDegree = 0 := by
    by_contra hn
    have hpos : 1 ≤ v.natDegree := by omega
    have hle : m ≤ (v ^ m).natDegree := by
      simpa only [natDegree_pow, Nat.mul_one, Nat.one_mul, Nat.mul_comm] using
        Nat.mul_le_mul_left m hpos
    omega
  have hvp : (v ^ m).natDegree = 0 := by simp [natDegree_pow, hv]
  have hx' : x = X - v ^ m := by rw [← he]; ring
  have hxone : x.natDegree = 1 := by
    have hlt : (v ^ m).natDegree < (X : Polynomial ℂ).natDegree := by
      rw [hvp, natDegree_X]; decide
    rw [hx', natDegree_sub_eq_left_of_natDegree_lt hlt, natDegree_X]
  have hxp : (x ^ m).natDegree = m := by simp [natDegree_pow, hxone]
  have hw : w.natDegree = m := by
    have hlt : z.natDegree < (x ^ m).natDegree := by simpa only [hxp] using hz
    change (z + x ^ m).natDegree = m
    rw [natDegree_add_eq_right_of_natDegree_lt hlt, hxp]
  have hwp : (w ^ m).natDegree = m * m := by simp [natDegree_pow, hw]
  have hy : y = v - w ^ m := by dsimp [v]; ring
  have hmpos : 0 < m := by omega
  have hlt : v.natDegree < (w ^ m).natDegree := by
    rw [hv, hwp]
    exact Nat.mul_pos hmpos hmpos
  refine ⟨hxone, ?_⟩
  rw [hy, natDegree_sub_eq_right_of_natDegree_lt hlt, hwp]

theorem calEveryCompletionLower (m : ℕ) (hm : 2 ≤ m)
    (φ : CalRing ≃ₐ[ℂ] CalRing) (i : Fin 3) (hφ : φ (MvPolynomial.X i) = calF m) :
    ∃ j : Fin 3, m ≤ MvPolynomial.degreeOf i (φ.symm (MvPolynomial.X j)) := by
  by_contra! hn
  let f := (calSlice i).comp φ.symm.toAlgHom
  have he : f (calF m) = X := by
    change calSlice i (φ.symm (calF m)) = X
    rw [← hφ, φ.symm_apply_apply]
    simp [calSlice]
  simp only [calF, calV, calW, map_add, map_pow] at he
  have hdeg (j : Fin 3) : (f (MvPolynomial.X j)).natDegree < m :=
    lt_of_le_of_lt (calSliceDegree i _) (hn j)
  obtain ⟨_, hy⟩ := calSectionDegrees m hm _ _ _ he (hdeg 0) (hdeg 2)
  have hylt := hdeg 1
  rw [hy] at hylt
  have hm2 : m ≤ m * m := by
    simpa using Nat.mul_le_mul_left m (show 1 ≤ m by omega)
  omega

abbrev CalQ (m : ℕ) := CalRing ⧸ Ideal.span {calF m}

noncomputable def calQuot (m : ℕ) : CalRing →ₐ[ℂ] CalQ m :=
  Ideal.Quotient.mkₐ ℂ _

noncomputable def calAt (m : ℕ) : CalRing →ₐ[ℂ] CalBase :=
  let x : CalBase := -(MvPolynomial.X 1 ^ m)
  MvPolynomial.aeval
    ![x, MvPolynomial.X 1 - MvPolynomial.X 0 ^ m, MvPolynomial.X 0 - x ^ m]

noncomputable def calLift (m : ℕ) : CalBase →ₐ[ℂ] CalQ m :=
  MvPolynomial.aeval ![calQuot m (calW m), calQuot m (calV m)]

theorem calAt_W (m : ℕ) : calAt m (calW m) = MvPolynomial.X 0 := by
  simp [calAt, calW]

theorem calAt_V (m : ℕ) : calAt m (calV m) = MvPolynomial.X 1 := by
  simp [calV, calAt, calW]

theorem calAt_F (m : ℕ) : calAt m (calF m) = 0 := by
  simp [calF, calAt, calV, calW]

theorem calLift_at (m : ℕ) : (calLift m).comp (calAt m) = calQuot m := by
  have h : calQuot m (calF m) = 0 := by
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    exact Ideal.subset_span (by simp)
  simp only [calF, map_add, map_pow] at h
  have hx : -(calQuot m (calV m) ^ m) = calQuot m (MvPolynomial.X 0) := by
    linear_combination -h
  ext i
  fin_cases i
  · simpa [calAt, calLift] using hx
  · simp [calAt, calLift, calV]
  · simp [calAt, calLift, hx, calW]

noncomputable def calDescent (m : ℕ) : CalQ m →ₐ[ℂ] CalBase := by
  have hk : Ideal.span {calF m} ≤ RingHom.ker (calAt m).toRingHom := by
    apply Ideal.span_le.mpr
    apply Set.singleton_subset_iff.mpr
    exact RingHom.mem_ker.mpr (calAt_F m)
  exact Ideal.Quotient.liftₐ _ (calAt m) (fun a ha => RingHom.mem_ker.mp (hk ha))

theorem calDescent_comp (m : ℕ) :
    (calDescent m).comp (calQuot m) = calAt m :=
  Ideal.Quotient.liftₐ_comp _ _ _

theorem calDescent_q (m : ℕ) (p : CalRing) :
    calDescent m (calQuot m p) = calAt m p :=
  DFunLike.congr_fun (calDescent_comp m) p

theorem calF_quotient (m : ℕ) : QuotientIsPolynomialRing 3 (calF m) := by
  refine ⟨AlgEquiv.ofAlgHom (calDescent m) (calLift m) ?_ ?_⟩
  · ext i
    fin_cases i <;> simp [calLift, calDescent_q, calAt_W, calAt_V]
  · apply Ideal.Quotient.algHom_ext ℂ
    change (calLift m).comp ((calDescent m).comp (calQuot m)) = calQuot m
    rw [calDescent_comp, calLift_at]

theorem calExact (m : ℕ) (hm : 2 ≤ m) :
    QuotientIsPolynomialRing 3 (calF m) ∧ IsCoordinate 3 (calF m) ∧
      IsLeast (calBounds (calF m)) m := by
  have hup := calAttainedUpper m (by omega)
  refine ⟨calF_quotient m, ?_, hup, ?_⟩
  · obtain ⟨φ, i, hi, _⟩ := hup
    exact ⟨φ, i, hi⟩
  · intro b hb
    obtain ⟨φ, i, hi, hb⟩ := hb
    obtain ⟨j, hj⟩ := calEveryCompletionLower m hm φ i hi
    exact hj.trans (hb j)

theorem calUnbounded (b : ℕ) :
    ∃ F : CalRing, QuotientIsPolynomialRing 3 F ∧ IsCoordinate 3 F ∧ b ∉ calBounds F := by
  obtain ⟨hq, hc, hleast⟩ := calExact (b + 2) (by omega)
  refine ⟨calF (b + 2), hq, hc, fun hb => ?_⟩
  have hbad : b + 2 ≤ b := hleast.2 hb
  omega



end Problem
