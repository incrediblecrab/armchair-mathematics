```lean
private theorem ce_formula {a b : ℕ} {V : Type u} [AddCommGroup V] [Module ℂ V]
    (E : SymPow a (SymPow b V) →ₗ[ℂ] ((Fin a → (V →ₗ[ℂ] ℂ)) → ℂ))
    (hE : ∀ (w : Fin a → Fin b → V) (f : Fin a → (V →ₗ[ℂ] ℂ)),
        E (symMonomial a (SymPow b V) (fun i => symMonomial b V (w i))) f =
          (a.factorial : ℂ)⁻¹ * ∑ τ : Equiv.Perm (Fin a),
            ∏ i : Fin a, ∏ j : Fin b, f i (w (τ i) j))
    (v : Fin b → Fin a → V) (f : Fin a → (V →ₗ[ℂ] ℂ)) :
    E (canonicalFormula a b V v) f =
      SymmetricAlgebra.lift ((re_pol a V f).comp (symPowSubmodule a V).subtype)
        (symMonomialRaw b (SymPow a V) (fun j => symMonomial a V (v j))) := by
  classical
  let G (j : Fin b) (π : Equiv.Perm (Fin a)) := ∏ i, f i (v j (π i))
  let F (σ : Fin b → Equiv.Perm (Fin a)) := ∏ j, G j (σ j)
  let e (τ : Equiv.Perm (Fin a)) :
      (Fin b → Equiv.Perm (Fin a)) ≃ (Fin b → Equiv.Perm (Fin a)) :=
    { toFun := fun σ j => τ.trans (σ j)
      invFun := fun σ j => τ.symm.trans (σ j)
      left_inv := by intro σ; funext j; ext i; simp
      right_inv := by intro σ; funext j; ext i; simp }
  have ht (τ : Equiv.Perm (Fin a)) :
      (∑ σ : Fin b → Equiv.Perm (Fin a), ∏ i, ∏ j, f i (v j (σ j (τ i)))) = ∑ σ, F σ := by
    calc
      _ = ∑ σ, F (e τ σ) := Finset.sum_congr rfl fun σ _ => Finset.prod_comm
      _ = _ := (e τ).sum_comp F
  have hp : (∑ σ, F σ) = ∏ j, ∑ π, G j π := (Fintype.prod_sum G).symm
  have hr (j : Fin b) :
      ((re_pol a V f).comp (symPowSubmodule a V).subtype) (symMonomial a V (v j)) =
        (a.factorial : ℂ)⁻¹ * ∑ π, G j π := re_pol_mono a V f (v j)
  have he (σ : Fin b → Equiv.Perm (Fin a)) :=
    hE (fun i j => v j (σ j i)) f
  simp only [canonicalFormula, map_smul, map_sum, Pi.smul_apply, Finset.sum_apply,
    smul_eq_mul, he]
  change _ = (SymmetricAlgebra.lift _) (∏ j, SymmetricAlgebra.ι ℂ (SymPow a V)
    (symMonomial a V (v j)))
  rw [map_prod]
  simp only [SymmetricAlgebra.lift_ι_apply, hr, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp only [ht, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul, hp, inv_pow]
  have hn : (a.factorial : ℂ) ≠ 0 := by exact_mod_cast a.factorial_ne_zero
  field_simp [hn]

theorem canonical_exists_unique (a b : ℕ) (V : Type u) [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] :
    ∃! μ : SymPow b (SymPow a V) →ₗ[ℂ] SymPow a (SymPow b V), IsCanonicalMap a b V μ := by
  classical
  obtain ⟨E, hinj, he⟩ := row_evaluation a b V
  let A : SymPow b (SymPow a V) →ₗ[ℂ] ((Fin a → (V →ₗ[ℂ] ℂ)) → ℂ) :=
    LinearMap.pi fun f =>
      (SymmetricAlgebra.lift ((re_pol a V f).comp (symPowSubmodule a V).subtype)).toLinearMap.comp
        (symPowSubmodule b (SymPow a V)).subtype
  have hA (v : Fin b → Fin a → V) :
      E (canonicalFormula a b V v) =
        A (symMonomial b (SymPow a V) (fun j => symMonomial a V (v j))) :=
    funext (ce_formula E he v)
  let Q := E.range.comap A
  have hQ : Q = ⊤ := by
    apply monomials_force_top
    let s := Set.range (symMonomial a V)
    have hs : Submodule.span ℂ s = ⊤ :=
      monomials_force_top a V _ (fun v => Submodule.subset_span ⟨v, rfl⟩)
    apply assembly_multilinear_mem (assembly_monomialML b (SymPow a V)) s hs Q
    intro w hw
    choose v hv using hw
    rw [← funext hv]
    exact ⟨_, hA v⟩
  let e := LinearEquiv.ofInjective E hinj
  let μ := e.symm.toLinearMap.comp (A.codRestrict E.range fun x =>
    show x ∈ Q by rw [hQ]; trivial)
  have hμ : IsCanonicalMap a b V μ := by
    intro v
    apply hinj
    let z := symMonomial b (SymPow a V) (fun j => symMonomial a V (v j))
    exact (congrArg Subtype.val (e.apply_symm_apply ((A.codRestrict E.range
      (fun x => show x ∈ Q by rw [hQ]; trivial)) z))).trans (hA v).symm
  exact ⟨μ, hμ, fun ν hν => canonical_maps_equal a b V ν μ hν hμ⟩

#check Matrix.det_vandermonde
#check Matrix.mulVecLin
#check Matrix.mulVecLin_apply
#check Matrix.nonsing_inv_mul
#check Matrix.mul_apply
#check Fintype.equivFinOfCardEq
#check Finset.exists_subset_card_eq
```
