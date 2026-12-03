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


private abbrev RPR (a : ℕ) := MvPolynomial (Fin a × Fin a) ℂ

private noncomputable def rpL {a : ℕ} (i : Fin a) : (Fin a → ℂ) →ₗ[ℂ] RPR a where
  toFun w := ∑ t, MvPolynomial.C (w t) * MvPolynomial.X (i, t)
  map_add' x y := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' c x := by
    simp [MvPolynomial.smul_eq_C_mul, Finset.mul_sum, mul_assoc]

private noncomputable def rpT {a m : ℕ} (v : Fin a → Fin m → Fin a → ℂ) : RPR a :=
  ∑ σ : Equiv.Perm (Fin a), ∏ i, ∏ j, rpL i (v (σ i) j)

private def rpW {a D : ℕ} (s : Fin D) (t : Fin a) : ℂ := (s.val : ℂ) ^ t.val

private theorem rp_frame {a D : ℕ} (B : Finset (Fin D)) (h : a ≤ B.card)
    (S : Submodule ℂ (Fin a → ℂ)) (hS : ∀ s ∈ B, rpW s ∈ S)
    (y : Fin a → ℂ) : y ∈ S := by
  classical
  obtain ⟨b, hb, hcard⟩ := Finset.exists_subset_card_eq h
  let e : Fin a ≃ ↥b := (Fintype.equivFinOfCardEq (by simpa using hcard)).symm
  let x : Fin a → ℂ := fun i => ((e i).val.val : ℂ)
  have hx : Function.Injective x := by
    intro i j hij
    apply e.injective
    apply Subtype.ext
    apply Fin.ext
    exact_mod_cast hij
  have hunit : IsUnit (Matrix.vandermonde x) :=
    Matrix.isUnit_iff_isUnit_det.mpr
      (isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr hx))
  obtain ⟨c, hc⟩ := (Matrix.vecMul_surjective_iff_isUnit.mpr hunit) y
  have hy : y = ∑ i, c i • (rpW (a := a) (e i).val) := by
    rw [← hc]
    ext t
    simp [Matrix.vecMul, dotProduct, rpW, x, Matrix.vandermonde, Finset.sum_apply]
  rw [hy]
  exact S.sum_mem fun i _ => S.smul_mem _ (hS _ (hb (e i).property))

private theorem rp_slot {a m : ℕ} (v : Fin a → Fin m → Fin a → ℂ) (p : Fin a) (k : Fin m) :
    ∃ F : (Fin a → ℂ) →ₗ[ℂ] RPR a, ∀ y,
      F y = rpT (Function.update v p (Function.update (v p) k y)) := by
  classical
  let K (σ : Equiv.Perm (Fin a)) : RPR a :=
    (∏ j ∈ Finset.univ.erase k, rpL (σ.symm p) (v p j)) *
    ∏ i ∈ Finset.univ.erase (σ.symm p), ∏ j, rpL i (v (σ i) j)
  let F : (Fin a → ℂ) →ₗ[ℂ] RPR a :=
    { toFun := fun y => ∑ σ : Equiv.Perm (Fin a), rpL (σ.symm p) y * K σ
      map_add' := by intro x y; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := by
        intro c x
        simp [MvPolynomial.smul_eq_C_mul, Finset.mul_sum, mul_assoc] }
  refine ⟨F, fun y => ?_⟩
  change (∑ σ : Equiv.Perm (Fin a), rpL (σ.symm p) y * K σ) = _
  unfold rpT
  apply Finset.sum_congr rfl
  intro σ _
  symm
  let v' := Function.update v p (Function.update (v p) k y)
  change (∏ i, ∏ j, rpL i (v' (σ i) j)) = _
  rw [← Finset.mul_prod_erase Finset.univ (fun i => ∏ j, rpL i (v' (σ i) j))
    (Finset.mem_univ (σ.symm p))]
  have hrest : (∏ i ∈ Finset.univ.erase (σ.symm p), ∏ j, rpL i (v' (σ i) j)) =
      ∏ i ∈ Finset.univ.erase (σ.symm p), ∏ j, rpL i (v (σ i) j) := by
    apply Finset.prod_congr rfl
    intro i hi
    have hn : σ i ≠ p := fun h =>
      (Finset.mem_erase.mp hi).1 (σ.injective (by simpa using h))
    simp [v', Function.update_of_ne hn]
  rw [hrest]
  simp only [Equiv.apply_symm_apply, v', Function.update_self]
  rw [← Finset.mul_prod_erase Finset.univ
    (fun j => rpL (σ.symm p) (Function.update (v p) k y j)) (Finset.mem_univ k)]
  simp only [Function.update_self]
  have hrest' : (∏ j ∈ Finset.univ.erase k, rpL (σ.symm p) (Function.update (v p) k y j)) =
      ∏ j ∈ Finset.univ.erase k, rpL (σ.symm p) (v p j) := by
    apply Finset.prod_congr rfl
    intro j hj
    rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  rw [hrest']
  simp [K, mul_assoc]



end Problem
