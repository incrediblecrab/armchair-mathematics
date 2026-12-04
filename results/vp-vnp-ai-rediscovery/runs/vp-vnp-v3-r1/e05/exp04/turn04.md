```lean
section CompressedGate

variable {F M N Z U V W : Type} [Field F]
  [AddCommGroup M] [Module F M] [AddCommGroup N] [Module F N]
  [AddCommGroup Z] [Module F Z] [AddCommGroup U] [Module F U]
  [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]

theorem layout_descend_bilinear (T : M →ₗ[F] N →ₗ[F] Z)
    (p : M →ₗ[F] U) (q : N →ₗ[F] V) (t : Z →ₗ[F] W)
    (a : U →ₗ[F] M) (b : V →ₗ[F] N)
    (ha : Function.RightInverse a p) (hb : Function.RightInverse b q)
    (hc : ∀ x x' y y', p x = p x' → q y = q y' → t (T x y) = t (T x' y')) :
    ∃ B : U →ₗ[F] V →ₗ[F] W, ∀ x y, B (p x) (q y) = t (T x y) := by
  let B : U →ₗ[F] V →ₗ[F] W :=
    { toFun := fun u => (t.comp (T (a u))).comp b
      map_add' := by
        intro u v
        ext z
        simp
      map_smul' := by
        intro k u
        ext z
        simp }
  refine ⟨B, fun x y => ?_⟩
  exact hc _ _ _ _ (ha (p x)) (hb (q y))

theorem layout_tensor_entry {ι κ : Type} [Fintype ι] [Fintype κ]
    (D : Module.Basis ι F M) (E : Module.Basis κ F N)
    (B : M →ₗ[F] N →ₗ[F] Z) (t : Z →ₗ[F] F) (x : M) (y : N) :
    t (B x y) =
      ∑ i, ∑ j, (D.repr x i) * ((E.repr y j) * t (B (D i) (E j))) := by
  classical
  calc
    _ = t (B (∑ i, D.repr x i • D i) (∑ j, E.repr y j • E j)) := by
      rw [D.sum_repr, E.sum_repr]
    _ = _ := by
      simp [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
        Finset.mul_sum, Finset.smul_sum]

#check LinearMap.exists_rightInverse_of_surjective
#check LinearMap.rangeRestrict_surjective
#check LinearMap.rangeRestrict
#check Module.finBasis
#check Module.Basis.coord_apply
#check Fintype.sum_prod_type

end CompressedGate
```
