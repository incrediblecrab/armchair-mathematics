```lean
open Matrix
open scoped BigOperators

theorem graph_smul_mv {R n : Type} [CommRing R] [Fintype n]
    (c : R) (A : Matrix n n R) (v : n → R) :
    (c • A).mulVec v = c • A.mulVec v := by
  funext j
  change (∑ k, (c * A j k) * v k) = c * ∑ k, A j k * v k
  simp only [Finset.mul_sum, mul_assoc]

theorem graph_kernel_detect {R n : Type} [CommRing R] [IsDomain R]
    [Fintype n] [DecidableEq n] (a b c : R) (B Z : Matrix n n R)
    (ha : a ≠ 0) (hd : (a • B - b • Z).det = 0)
    (hi : (B + c • Z).det ≠ 0) :
    ∃ v : n → R, (a • B - b • Z).mulVec v = 0 ∧ Z.mulVec v ≠ 0 := by
  obtain ⟨v, hv, he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
  refine ⟨v, he, ?_⟩
  intro hz
  have hb : B.mulVec v = 0 := by
    rw [Matrix.sub_mulVec, graph_smul_mv, graph_smul_mv, hz, smul_zero, sub_zero] at he
    funext j
    exact (mul_eq_zero.mp (congrFun he j)).resolve_left ha
  apply hi
  apply Matrix.exists_mulVec_eq_zero_iff.mp
  exact ⟨v, hv, by rw [Matrix.add_mulVec, graph_smul_mv, hz, hb, smul_zero, add_zero]⟩

def graphPair {R n : Type} [CommRing R] [Fintype n] (A : Matrix n n R)
    (w v : n → R) : R := w ⬝ᵥ A.mulVec v

theorem graphPair_symm {R n : Type} [CommRing R] [Fintype n] (A : Matrix n n R)
    (hs : A.IsSymm) (w v : n → R) : graphPair A w v = graphPair A v w := by
  unfold graphPair
  rw [Matrix.dotProduct_mulVec, ← hs, Matrix.vecMul_transpose, hs, dotProduct_comm]

theorem graphPair_null {R n I : Type} [CommRing R] [Fintype n] [Fintype I]
    (A : I → Matrix n n R) (Z : Matrix n n R) (x : I → R) (a b : R) (w v : n → R)
    (hk : (a • (∑ i, x i • A i) - b • Z).mulVec v = 0) :
    a * (∑ i, x i * graphPair (A i) w v) = b * graphPair Z w v := by
  rw [Matrix.sub_mulVec, sub_eq_zero, graph_smul_mv, graph_smul_mv, Matrix.sum_mulVec] at hk
  have h := congrArg (fun u => w ⬝ᵥ u) hk
  simpa only [dotProduct_smul, dotProduct_sum, graph_smul_mv, smul_eq_mul, graphPair] using h

theorem graph_pencil_twoPoint {R n I : Type} [CommRing R] [Fintype n] [Fintype I]
    (A : I → Matrix n n R) (Z : Matrix n n R) (hs : ∀ i, (A i).IsSymm) (hz : Z.IsSymm)
    (x y : I → R) (ax bx ay by' : R) (v w : n → R)
    (hx : (ax • (∑ i, x i • A i) - bx • Z).mulVec v = 0)
    (hy : (ay • (∑ i, y i • A i) - by' • Z).mulVec w = 0) :
    (bx * ay - by' * ax) * graphPair Z w v =
      ∑ i, (x i - y i) * (ay * ax * graphPair (A i) w v) := by
  have h₁ := graphPair_null A Z x ax bx w v hx
  have h₂ := graphPair_null A Z y ay by' v w hy
  simp only [graphPair_symm _ hz v w, graphPair_symm _ (hs _) v w] at h₂
  calc
    _ = ay * (bx * graphPair Z w v) - ax * (by' * graphPair Z w v) := by ring
    _ = (ay * ax) * ((∑ i, x i * graphPair (A i) w v) -
        ∑ i, y i * graphPair (A i) w v) := by rw [← h₁, ← h₂]; ring
    _ = _ := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring

#check Matrix.PosSemidef.posSemidef_iff
#check Matrix.isHermitian_iff_isSelfAdjoint
#check Matrix.le_iff
#check Matrix.nonneg_iff_posSemidef
#check StarOrderedRing.nonneg_iff
#check CStarAlgebra.nonneg_iff_eq_star_mul_self
#check CFC.sqrt_nonneg
#check IsSelfAdjoint.star_eq
#check Matrix.IsHermitian.spectral_theorem
#check Derivation.map_sum
#check MvPolynomial.eval₂Hom_X'
```
