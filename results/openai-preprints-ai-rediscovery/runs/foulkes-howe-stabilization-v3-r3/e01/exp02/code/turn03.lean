import Mathlib

universe u

namespace Problem

noncomputable def symMonomialRaw (n : ℕ) (V : Type u) [AddCommGroup V] [Module ℂ V]
    (v : Fin n → V) : SymmetricAlgebra ℂ V :=
  ∏ i : Fin n, SymmetricAlgebra.ι ℂ V (v i)

noncomputable def symPowSubmodule (n : ℕ) (V : Type u) [AddCommGroup V] [Module ℂ V] :
    Submodule ℂ (SymmetricAlgebra ℂ V) :=
  Submodule.span ℂ (Set.range (symMonomialRaw n V))

abbrev SymPow (n : ℕ) (V : Type u) [AddCommGroup V] [Module ℂ V] :=
  ↥(symPowSubmodule n V)

noncomputable def symMonomial (n : ℕ) (V : Type u) [AddCommGroup V] [Module ℂ V]
    (v : Fin n → V) : SymPow n V :=
  ⟨symMonomialRaw n V v, Submodule.subset_span (Set.mem_range_self v)⟩

noncomputable def canonicalFormula (a b : ℕ) (V : Type u) [AddCommGroup V] [Module ℂ V]
    (v : Fin b → Fin a → V) : SymPow a (SymPow b V) := by
  classical
  exact
    ((a.factorial : ℂ) ^ b)⁻¹ •
      ∑ σ : Fin b → Equiv.Perm (Fin a),
        symMonomial a (SymPow b V)
          (fun i => symMonomial b V (fun j => v j ((σ j) i)))

def IsCanonicalMap (a b : ℕ) (V : Type u) [AddCommGroup V] [Module ℂ V]
    (μ : SymPow b (SymPow a V) →ₗ[ℂ] SymPow a (SymPow b V)) : Prop :=
  ∀ v : Fin b → Fin a → V,
    μ (symMonomial b (SymPow a V) (fun j => symMonomial a V (v j))) =
      canonicalFormula a b V v

def P : Prop :=
  ∃ k : ℕ, ∀ (V : Type u) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (a b : ℕ),
    2 ≤ a → a ^ k + k ≤ b →
      ∃ μ : SymPow b (SymPow a V) →ₗ[ℂ] SymPow a (SymPow b V),
        IsCanonicalMap a b V μ ∧ Function.Surjective μ ∧
          ∀ ν : SymPow b (SymPow a V) →ₗ[ℂ] SymPow a (SymPow b V),
            IsCanonicalMap a b V ν → ν = μ


noncomputable def smMulti (n : ℕ) (V : Type u) [AddCommGroup V] [Module ℂ V] :
    MultilinearMap ℂ (fun _ : Fin n => V) (SymPow n V) :=
  (((MultilinearMap.mkPiAlgebra ℂ (Fin n) (SymmetricAlgebra ℂ V)).compLinearMap
    (fun _ => SymmetricAlgebra.ι ℂ V)).codRestrict (symPowSubmodule n V)
      (fun v => (symMonomial n V v).property))

theorem smMulti_apply (n : ℕ) (V : Type u) [AddCommGroup V] [Module ℂ V] (v : Fin n → V) :
    smMulti n V v = symMonomial n V v := rfl

theorem sm_const_range (a b : ℕ) (V : Type u) [AddCommGroup V] [Module ℂ V]
    (μ : SymPow b (SymPow a V) →ₗ[ℂ] SymPow a (SymPow b V))
    (hμ : IsCanonicalMap a b V μ) (v : Fin b → V) :
    symMonomial a (SymPow b V) (fun _ => symMonomial b V v) ∈ μ.range := by
  classical
  refine ⟨_, (hμ (fun j _ => v j)).trans ?_⟩
  simp only [canonicalFormula, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_perm, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ, Nat.cast_pow, smul_smul]
  simp [Nat.factorial_ne_zero]

noncomputable def smTensorMon {ι : Type*} (A : Type u) [CommSemiring A] [Algebra ℂ A] :
    (ι → A) →* PiTensorProduct ℂ (fun _ : ι => A) where
  toFun := PiTensorProduct.tprod ℂ
  map_one' := PiTensorProduct.one_def.symm
  map_mul' x y := (PiTensorProduct.tprod_mul_tprod x y).symm

theorem smTensorSlots {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Type u} [CommSemiring A] [Algebra ℂ A] (x : ι → A) :
    (∏ i, PiTensorProduct.singleAlgHom (R := ℂ) (A := fun _ : ι => A) i (x i)) =
      PiTensorProduct.tprod ℂ x := by
  classical
  change (∏ i, smTensorMon A (Pi.mulSingle i (x i))) = smTensorMon A x
  rw [← map_prod]
  congr 1
  funext i
  simp [Finset.prod_apply, Finset.prod_pi_mulSingle]

theorem sm_diag_range (a b : ℕ)
    (h :
      let L (i : Fin a) (w : Fin a → ℂ) : MvPolynomial (Fin a × Fin a) ℂ :=
        ∑ t : Fin a, MvPolynomial.C (w t) * MvPolynomial.X (i, t)
      let N (w : Fin a → ℂ) := ∏ i : Fin a, L i w
      (∑ σ : Equiv.Perm (Fin a), ∏ i : Fin a,
          (MvPolynomial.X (i, σ i) : MvPolynomial (Fin a × Fin a) ℂ) ^ b) ∈
        Submodule.span ℂ (Set.range (fun w : Fin b → Fin a → ℂ =>
          ∏ j : Fin b, N (w j)))))
    (V : Type u) [AddCommGroup V] [Module ℂ V]
    (μ : SymPow b (SymPow a V) →ₗ[ℂ] SymPow a (SymPow b V))
    (hμ : IsCanonicalMap a b V μ) (v : Fin a → V) :
    symMonomial a (SymPow b V) (fun i => symMonomial b V (fun _ => v i)) ∈ μ.range := by
  classical
  let A := SymmetricAlgebra ℂ V
  let inc (i : Fin a) := PiTensorProduct.singleAlgHom (R := ℂ) (A := fun _ : Fin a => A) i
  let ev := MvPolynomial.aeval (R := ℂ) (fun p : Fin a × Fin a => inc p.1 (SymmetricAlgebra.ι ℂ V (v p.2)))
  obtain ⟨q,hq⟩ := (symPowSubmodule b V).exists_isCompl
  let pr := (symPowSubmodule b V).projectionOnto q hq
  let fold := PiTensorProduct.lift ((smMulti a (SymPow b V)).compLinearMap (fun _ => pr))
  let F := fold.comp ev.toLinearMap
  have hp (u : Fin a → Fin b → V) :
      fold (∏ i, inc i (symMonomialRaw b V (u i))) =
        symMonomial a (SymPow b V) (fun i => symMonomial b V (u i)) := by
    rw [show (∏ i, inc i (symMonomialRaw b V (u i))) = _ from smTensorSlots _]
    simp only [fold, PiTensorProduct.lift.tprod, MultilinearMap.compLinearMap_apply,
      smMulti_apply]
    congr 1
    funext i
    exact Submodule.linearProjOfIsCompl_apply_left hq (symMonomial b V (u i))
  have hg (w : Fin b → Fin a → ℂ) :
      F (∏ j, ∏ i, ∑ t, MvPolynomial.C (w j t) * MvPolynomial.X (i,t)) ∈ μ.range := by
    let y (j : Fin b) := ∑ t, w j t • v t
    have hl (j : Fin b) (i : Fin a) :
        ev (∑ t, MvPolynomial.C (w j t) * MvPolynomial.X (i,t)) =
          inc i (SymmetricAlgebra.ι ℂ V (y j)) := by
      simp [ev, y, Algebra.smul_def, map_sum]
    change fold (ev _) ∈ _
    simp only [map_prod, hl]
    rw [Finset.prod_comm]
    simp only [← map_prod]
    exact (hp (fun _ => y)) ▸ sm_const_range a b V μ hμ y
  have hs := (Submodule.span_le.mpr (p := μ.range.comap F)
    (by rintro _ ⟨w,rfl⟩; exact hg w)) h
  change F _ ∈ μ.range at hs
  have hd (σ : Equiv.Perm (Fin a)) :
      F (∏ i, (MvPolynomial.X (i, σ i)) ^ b) =
        symMonomial a (SymPow b V) (fun i => symMonomial b V (fun _ => v i)) := by
    change fold (ev _) = _
    simp only [ev, map_prod, map_pow, MvPolynomial.aeval_X, ← map_pow]
    have e := hp (fun i _ => v (σ i))
    simp only [symMonomialRaw, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at e
    rw [e]
    apply Subtype.ext
    exact σ.prod_comp (fun i => SymmetricAlgebra.ι ℂ (SymPow b V) (symMonomial b V (fun _ => v i)))
  rw [map_sum] at hs
  simp only [hd, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℂ] at hs
  simpa [smul_smul, Nat.factorial_ne_zero] using μ.range.smul_mem (a.factorial : ℂ)⁻¹ hs

#check MultilinearMap.ext_of_span_eq_top
#check MultilinearMap.ext_of_span_eq_top'
#check Submodule.span_range_eq_top_iff
#check Finsupp.mem_span_range_iff_exists_finsupp
#check Finsupp.total_apply
#check Polynomial.sum_C_mul_X_eq
#check Submodule.dualAnnihilator_dualCoannihilator
#check Module.Dual.eq_zero_of_forall_dual_apply_eq_zero
#check Submodule.mkQ
#check Polynomial.coeff_map
#check Function.Bijective.of_finite
#check Equiv.Perm.sum_comp



end Problem
