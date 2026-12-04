```lean
namespace LBVerify

abbrev Pxy (K I : Type) [Field K] := MvPolynomial (I ⊕ I) K
abbrev Pxyb (K I : Type) [Field K] := MvPolynomial ((I ⊕ I) ⊕ I) K

variable {K I : Type} [Field K] [DecidableEq I]

noncomputable def bit (i : I) : Pxyb K I := X (.inr i)
noncomputable def xx (i : I) : Pxyb K I := X (.inl (.inl i))
noncomputable def yy (i : I) : Pxyb K I := X (.inl (.inr i))

noncomputable def S (T : Finset I) : Pxyb K I := ∑ i ∈ T, bit i * xx i
noncomputable def A (T : Finset I) : Pxyb K I := ∏ i ∈ T, (1 - bit i)
noncomputable def excl (T : Finset I) (i : I) : Pxyb K I :=
  ∏ j ∈ T, if j = i then 1 else (1 - bit j)
noncomputable def L (T : Finset I) : Pxyb K I :=
  ∑ i ∈ T, (yy i * bit i) * excl T i

theorem excl_new (T : Finset I) {j : I} (hj : j ∉ T) :
    excl (insert j T) j = (A T : Pxyb K I) := by
  classical
  rw [excl, Finset.prod_insert hj, if_pos rfl, one_mul]
  apply Finset.prod_congr rfl
  intro i hi
  rw [if_neg (show i ≠ j from fun h => hj (h ▸ hi))]

theorem L_insert (T : Finset I) {j : I} (hj : j ∉ T) :
    L (insert j T) = (yy j * bit j) * A T + (1 - bit j) * (L T : Pxyb K I) := by
  classical
  rw [L, Finset.sum_insert hj, excl_new T hj]
  congr 1
  unfold L
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hji : j ≠ i := fun h => hj (h.symm ▸ hi)
  rw [excl, Finset.prod_insert hj, if_neg hji]
  unfold excl
  ring

noncomputable def substB (e : I → Bool) : Pxyb K I →ₐ[K] Pxy K I :=
  aeval (Sum.elim X fun i => if e i then 1 else 0)

def single (i j : I) : Bool := decide (j = i)

theorem sub_bit (e : I → Bool) (i : I) :
    substB e (bit i : Pxyb K I) = if e i then 1 else 0 := by
  simp [substB, bit]

theorem S_single [Fintype I] (i : I) :
    substB (single i) (S Finset.univ : Pxyb K I) = X (.inl i) := by
  classical
  unfold S
  rw [map_sum, Finset.sum_eq_single i]
  · simp [map_mul, sub_bit, single, substB, bit, xx]
  · intro j _ hji
    rw [map_mul, sub_bit]
    simp [single, hji]
  · simp

theorem excl_single [Fintype I] (i : I) :
    substB (single i) (excl Finset.univ i : Pxyb K I) = 1 := by
  classical
  rw [excl, map_prod]
  apply Finset.prod_eq_one
  intro j _
  by_cases h : j = i
  · simp [h]
  · simp [h, sub_bit, single]

theorem summand_zero [Fintype I] (e : I → Bool) (i : I) (he : e ≠ single i) :
    substB e ((yy i * bit i) * excl Finset.univ i : Pxyb K I) = 0 := by
  classical
  by_cases hb : e i = true
  · have hj : ∃ j, j ≠ i ∧ e j = true := by
      by_contra! h
      apply he
      funext j
      by_cases hji : j = i
      · simp [single, hji, hb]
      · cases hbj : e j <;> simp_all [single]
    obtain ⟨j, hji, hj⟩ := hj
    have hz : substB e (excl Finset.univ i : Pxyb K I) = 0 := by
      rw [excl, map_prod]
      apply Finset.prod_eq_zero (Finset.mem_univ j)
      simp [hji, sub_bit, hj]
    rw [map_mul, hz, mul_zero]
  · rw [map_mul, map_mul, sub_bit]
    simp [hb]

noncomputable def verifier [Fintype I] (d : ℕ) : Pxyb K I :=
  L Finset.univ * S Finset.univ ^ d

theorem projection [Fintype I] (d : ℕ) :
    (∑ e : I → Bool, substB e (verifier d : Pxyb K I)) =
      ∑ i : I, X (.inr i) * X (.inl i)^d := by
  classical
  let term (i : I) (e : I → Bool) : Pxy K I :=
    substB e ((yy i * bit i) * excl Finset.univ i) * substB e (S Finset.univ)^d
  calc
    _ = ∑ e : I → Bool, ∑ i : I, term i e := by
      apply Finset.sum_congr rfl
      intro e _
      simp only [verifier, L, map_mul, map_pow, map_sum, Finset.sum_mul, term]
    _ = ∑ i : I, ∑ e : I → Bool, term i e := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_eq_single (single i)]
      · unfold term
        rw [map_mul, map_mul, sub_bit, excl_single, S_single]
        simp [single, substB, yy]
      · intro e _ he
        simp only [term, summand_zero e i he, zero_mul]
      · simp

#check MvPolynomial.totalDegree_finsetSum_le
#check MvPolynomial.totalDegree_finsetProd
#check MvPolynomial.totalDegree_finsetProd_le
#check MvPolynomial.totalDegree_sum
#check MvPolynomial.totalDegree_prod
#check MvPolynomial.totalDegree_sub
#check MvPolynomial.totalDegree_add
#check MvPolynomial.totalDegree_pow
#check MvPolynomial.totalDegree_mul
#check MvPolynomial.totalDegree_X
#check Finset.sup_le

end LBVerify
```
