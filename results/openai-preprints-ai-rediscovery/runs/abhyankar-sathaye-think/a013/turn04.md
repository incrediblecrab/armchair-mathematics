```lean
open MvPolynomial

private theorem contracted_pderiv_degree {ι : Type*} (i : ι) (p : MvPolynomial ι ℂ) :
    (pderiv i p).totalDegree ≤ p.totalDegree - 1 := by
  classical
  change Finset.sup _ _ ≤ _
  apply Finset.sup_le
  intro m hm
  have hc : (pderiv i p).coeff m ≠ 0 := by
    first
    | exact MvPolynomial.mem_support_iff.mp hm
    | exact Finsupp.mem_support_iff.mp hm
  rw [MvPolynomial.coeff_pderiv] at hc
  have lower {e : ι →₀ ℕ} (he : p.coeff e ≠ 0) :
      e.sum (fun _ k => k) ≤ p.totalDegree := by
    apply Finset.le_sup (f := fun d : ι →₀ ℕ => d.sum fun _ k => k)
    first
    | exact MvPolynomial.mem_support_iff.mpr he
    | exact Finsupp.mem_support_iff.mpr he
  have h := lower (left_ne_zero_of_mul hc)
  have addWeight (u v : ι →₀ ℕ) :
      (u + v).sum (fun _ k => k) =
        u.sum (fun _ k => k) + v.sum (fun _ k => k) := by
    first
    | apply Finsupp.sum_add_index' <;> intros <;> simp
    | apply Finsupp.sum_add_index <;> intros <;> simp
  have singleWeight : (Finsupp.single i (1 : ℕ)).sum (fun _ k => k) = 1 := by simp
  rw [addWeight, singleWeight] at h
  change m.sum (fun _ k => k) ≤ p.totalDegree - 1
  omega

/-- If a divisor contracts both bases of a power sum to scalars but their
Jacobian has a nonzero minor, the divisor has strictly smaller degree than
every translate of the sum. In particular it cannot be the translate itself. -/
theorem contracted_power_sum_degree {ι : Type*} (U V H : MvPolynomial ι ℂ)
    (s t c : ℂ) (a b : ℕ) (i j : ι)
    (hu : H ∣ U - C s) (hv : H ∣ V - C t)
    (hminor : pderiv i U * pderiv j V - pderiv j U * pderiv i V ≠ 0) :
    H.totalDegree < (U ^ (a + 2) + V ^ (b + 2) - C c).totalDegree := by
  let R := MvPolynomial ι ℂ
  let J (p q : R) := pderiv i p * pderiv j q - pderiv j p * pderiv i q
  let W := U ^ (a + 2) + V ^ (b + 2) - C c
  have hJ : J U V ≠ 0 := hminor
  have dC (l : ι) (z : ℂ) : pderiv l (C z : R) = 0 := by simp
  obtain ⟨u, eu⟩ := hu
  obtain ⟨v, ev⟩ := hv
  have eU : U = C s + H * u := by linear_combination eu
  have eV : V = C t + H * v := by linear_combination ev
  have divides : H ∣ J U V := by
    refine ⟨H * J u v + u * J H v + v * J u H, ?_⟩
    dsimp only [J]
    rw [eU, eV]
    simp only [map_add, dC, zero_add, Derivation.leibniz, smul_eq_mul]
    ring
  obtain ⟨w, ew⟩ := divides
  have hH : H ≠ 0 := fun e => hJ (by rw [ew, e, zero_mul])
  have hw : w ≠ 0 := fun e => hJ (by rw [ew, e, mul_zero])
  have hlow : H.totalDegree ≤ (J U V).totalDegree := by
    rw [ew, totalDegree_mul_of_isDomain hH hw]
    omega
  have hnU : U ≠ 0 := fun e => hJ (by simp [J, e])
  have hnV : V ≠ 0 := fun e => hJ (by simp [J, e])
  have hpos : 0 < U.totalDegree := by
    apply Nat.pos_of_ne_zero
    intro hz
    obtain ⟨d, ed⟩ : ∃ d : ℂ, U = C d :=
      ⟨_, totalDegree_eq_zero_iff_eq_C.mp hz⟩
    exact hJ (by simp [J, ed])
  have mulDeg (p q : R) : (p*q).totalDegree ≤ p.totalDegree + q.totalDegree := by
    by_cases hp : p = 0
    · simp [hp]
    by_cases hq : q = 0
    · simp [hq]
    exact (totalDegree_mul_of_isDomain hp hq).le
  have jDeg (p q : R) : (J p q).totalDegree ≤
      (p.totalDegree - 1) + (q.totalDegree - 1) :=
    (totalDegree_sub _ _).trans (max_le
      ((mulDeg _ _).trans (Nat.add_le_add (contracted_pderiv_degree i p)
        (contracted_pderiv_degree j q)))
      ((mulDeg _ _).trans (Nat.add_le_add (contracted_pderiv_degree j p)
        (contracted_pderiv_degree i q))))
  have dp (l : ι) (p : R) (k : ℕ) : pderiv l (p ^ (k + 1)) =
      C ((k + 1 : ℕ) : ℂ) * p ^ k * pderiv l p := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ p (k + 1), Derivation.leibniz, ih]
      simp only [smul_eq_mul, Nat.cast_succ, map_add, map_one, pow_succ]
      ring
  have dW (l : ι) : pderiv l W =
      C ((a + 2 : ℕ) : ℂ) * U ^ (a + 1) * pderiv l U +
      C ((b + 2 : ℕ) : ℂ) * V ^ (b + 1) * pderiv l V := by
    dsimp only [W]
    rw [map_sub, map_add, dC, sub_zero, dp l U (a + 1), dp l V (b + 1)]
  have ju : J U W = C ((b + 2 : ℕ) : ℂ) * V ^ (b + 1) * J U V := by
    simp only [J, dW]
    ring
  have jv : J W V = C ((a + 2 : ℕ) : ℂ) * U ^ (a + 1) * J U V := by
    simp only [J, dW]
    ring
  have powDeg (p : R) (hp : p ≠ 0) (k : ℕ) :
      (p ^ k).totalDegree = k * p.totalDegree := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, totalDegree_mul_of_isDomain (pow_ne_zero _ hp) hp, ih, Nat.succ_mul]
  have scaleDeg (p : R) (hp : p ≠ 0) (d k : ℕ) :
      (C ((d + 2 : ℕ) : ℂ) * p ^ k * J U V).totalDegree =
        k * p.totalDegree + (J U V).totalDegree := by
    have hc : ((d + 2 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (show d + 2 ≠ 0 by omega)
    have hC : (C ((d + 2 : ℕ) : ℂ) : R) ≠ 0 := by simpa using hc
    rw [totalDegree_mul_of_isDomain (mul_ne_zero hC (pow_ne_zero k hp)) hJ,
      totalDegree_mul_of_isDomain hC (pow_ne_zero k hp), totalDegree_C, zero_add, powDeg p hp k]
  have h₁ := jDeg U W
  have h₂ := jDeg W V
  rw [ju, scaleDeg V hnV b (b + 1)] at h₁
  rw [jv, scaleDeg U hnU a (a + 1)] at h₂
  simp only [Nat.add_mul, Nat.one_mul] at h₁ h₂
  change H.totalDegree < W.totalDegree
  omega
```
