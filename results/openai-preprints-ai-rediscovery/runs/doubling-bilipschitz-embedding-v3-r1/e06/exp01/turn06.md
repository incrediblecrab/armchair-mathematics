```lean
open scoped Matrix

#check WithLp.linearEquiv
#check Submodule.equivMapOfInjective
#check LinearEquiv.submoduleMap
#check LinearMap.finrank_range_of_inj
#check Matrix.PosSemidef.isHermitian
#check Matrix.PosSemidef.eigenvalues_nonneg
#check Matrix.IsHermitian.spectral_theorem
#check Matrix.IsHermitian.eigenvectorUnitary
#check Matrix.PosSemidef.ofReal
#check Matrix.nonneg_iff_posSemidef
#check Matrix.posSemidef_iff_nonneg
#check CFC.sqrt_mul_sqrt_self
#check CFC.sqrt_nonneg
#check IsSelfAdjoint.star_eq
#check IsSelfAdjoint.of_nonneg
#check CStarAlgebra.nonneg_iff_eq_star_mul_self
#check Matrix.star_eq_conjTranspose
#check Matrix.col_apply
#check WithLp.ofLp_toLp
#check LinearIsometryEquiv.ofEq
#check Subtype.dist_eq

namespace GramTests

private theorem factor_probe {X : Type*} [Fintype X] [DecidableEq X]
    (G : Matrix X X ℝ) (hG : G.PosSemidef) :
    ∃ B : Matrix X X ℝ, G = Bᴴ * B := by
  exact?

theorem gram_dist {J X : Type*} [Fintype J] (B : Matrix J X ℝ) (x y : X) :
    dist (WithLp.toLp 2 (B.col x) : EuclideanSpace ℝ J) (WithLp.toLp 2 (B.col y)) ^ 2 =
      (Bᴴ * B) x x + (Bᴴ * B) y y - (Bᴴ * B) x y - (Bᴴ * B) y x := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  simp only [WithLp.ofLp_toLp, Matrix.col_apply, Real.dist_eq, sq_abs, Matrix.mul_apply,
    Matrix.conjTranspose_apply, star_trivial, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun i _ => by ring)

end GramTests
```
