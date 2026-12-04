```lean
open scoped BigOperators
open Matrix

theorem graph_cross_clear {R I : Type} [CommRing R] [Fintype I]
    (x y G : I → R) (ax ay bx by' H : R)
    (hx : ax * (∑ i, x i * G i) = bx * H)
    (hy : ay * (∑ i, y i * G i) = by' * H) :
    (bx * ay - by' * ax) * H = ∑ i, (x i - y i) * (ay * ax * G i) := by
  calc
    _ = ay * (bx * H) - ax * (by' * H) := by ring
    _ = (ay * ax) * ((∑ i, x i * G i) - ∑ i, y i * G i) := by rw [← hx, ← hy]; ring
    _ = _ := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring

theorem graph_kernel_detect {R n : Type} [CommRing R] [IsDomain R]
    [Fintype n] [DecidableEq n] (a b c : R) (B Z : Matrix n n R)
    (ha : a ≠ 0) (hd : (a • B - b • Z).det = 0)
    (hi : (B + c • Z).det ≠ 0) :
    ∃ v : n → R, (a • B - b • Z).mulVec v = 0 ∧ Z.mulVec v ≠ 0 := by
  obtain ⟨v, hv, he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
  refine ⟨v, he, ?_⟩
  intro hz
  have hb : B.mulVec v = 0 := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec_assoc, Matrix.smul_mulVec_assoc, hz,
      smul_zero, sub_zero] at he
    funext j
    exact (mul_eq_zero.mp (congrFun he j)).resolve_left ha
  apply hi
  apply Matrix.exists_mulVec_eq_zero_iff.mpr
  exact ⟨v, hv, by rw [Matrix.add_mulVec, Matrix.smul_mulVec_assoc, hz, hb, smul_zero, add_zero]⟩

#check Matrix.dotProduct_mulVec
#check Matrix.vecMul_transpose
#check Matrix.mulVec_mulVec
#check Matrix.smul_mulVec_assoc
#check dotProduct_smul
#check dotProduct_sum
#check Finset.sum_dotProduct
#check Matrix.sum_mulVec
#check Matrix.map_mulVec
#check RingHom.map_det
#check Matrix.det_smul
#check Matrix.PosSemidef.sqrt
#check CFC.sqrt_mul_sqrt_self
#check Matrix.PosSemidef.isHermitian
example {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) (h : A.PosSemidef) :
    ∃ T : Matrix n n ℝ, A = T.conjTranspose * T := by exact?
```

