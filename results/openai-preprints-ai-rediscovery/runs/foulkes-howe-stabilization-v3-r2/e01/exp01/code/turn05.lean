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


private theorem re_sep (W : Type*) [AddCommGroup W] [Module ℂ W]
    (x : SymmetricAlgebra ℂ W)
    (h : ∀ g : W →ₗ[ℂ] ℂ, SymmetricAlgebra.lift g x = 0) : x = 0 := by
  classical
  let e := SymmetricAlgebra.equivMvPolynomial (Module.Free.chooseBasis ℂ W)
  apply e.injective
  rw [map_zero]
  apply MvPolynomial.funext
  intro t
  let A := (MvPolynomial.aeval (R := ℂ) t).comp e.toAlgHom
  have H := h (SymmetricAlgebra.lift.symm A)
  rw [Equiv.apply_symm_apply] at H
  simpa [A, MvPolynomial.aeval_eq_eval] using H

private theorem re_finite (b : ℕ) (V : Type*) [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] : FiniteDimensional ℂ (SymPow b V) := by
  classical
  let I := LinearMap.range (SymmetricAlgebra.ι ℂ V)
  have hI : I.FG := I.fg_iff_finiteDimensional.mpr
    (LinearMap.finiteDimensional_range _)
  let : FiniteDimensional ℂ ↥(I ^ b) :=
    (I ^ b).fg_iff_finiteDimensional.mp (hI.pow b)
  apply Submodule.finiteDimensional_of_le (S₂ := I ^ b)
  apply Submodule.span_le.mpr
  rintro _ ⟨v, rfl⟩
  have hp (s : Finset (Fin b)) :
      ∏ i ∈ s, SymmetricAlgebra.ι ℂ V (v i) ∈ I ^ s.card := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, pow_succ']
      exact Submodule.mul_mem_mul (show SymmetricAlgebra.ι ℂ V (v i) ∈ I from ⟨_, rfl⟩) ih
  simpa [symMonomialRaw] using hp Finset.univ

private noncomputable def re_ev (b : ℕ) (V : Type*) [AddCommGroup V] [Module ℂ V]
    (f : V →ₗ[ℂ] ℂ) : SymPow b V →ₗ[ℂ] ℂ :=
  (SymmetricAlgebra.lift f).toLinearMap.comp (symPowSubmodule b V).subtype

private theorem re_span (b : ℕ) (V : Type*) [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] :
    Submodule.span ℂ (Set.range (re_ev b V)) = ⊤ := by
  classical
  let := re_finite b V
  let S := Submodule.span ℂ (Set.range (re_ev b V))
  change S = ⊤
  have h : S.dualCoannihilator = ⊥ := by
    apply le_antisymm _ bot_le
    intro x hx
    change x = 0
    apply Subtype.ext
    apply re_sep
    intro f
    have hf : re_ev b V f ∈ S := Submodule.subset_span (Set.mem_range_self f)
    exact (Submodule.mem_dualCoannihilator x).mp hx _ hf
  rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := S), h, Submodule.dualAnnihilator_bot]

private noncomputable def re_deg (a : ℕ) (k : Fin a → Fin a) : Fin a →₀ ℕ :=
  ∑ i, Finsupp.single (k i) 1

private theorem re_deg_iff (a : ℕ) (k : Fin a → Fin a) :
    re_deg a k = re_deg a id ↔ Function.Bijective k := by
  classical
  constructor
  · intro h
    apply Finite.surjective_iff_bijective.mp
    intro j
    by_contra hn
    have hh (i : Fin a) : k i ≠ j := fun hij => hn ⟨i, hij⟩
    have H := DFunLike.congr_fun h j
    simp [re_deg, Finsupp.finsetSum_apply, Finsupp.single_apply, hh] at H
  · intro h
    exact (Equiv.ofBijective k h).sum_comp (fun j => Finsupp.single j (1 : ℕ))

private theorem re_prod_mono (a : ℕ) (s : Finset (Fin a)) (k : Fin a → Fin a)
    (d : Fin a → ℂ) :
    ∏ i ∈ s, (MvPolynomial.monomial (Finsupp.single (k i) 1)) (d i) =
    (MvPolynomial.monomial (∑ i ∈ s, Finsupp.single (k i) 1)) (∏ i ∈ s, d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih => simp only [Finset.prod_insert hj, Finset.sum_insert hj, ih,
      MvPolynomial.monomial_mul]

private theorem re_coeff (a : ℕ) (c : Fin a → Fin a → ℂ) :
    MvPolynomial.coeff (re_deg a id)
      (∏ i, ∑ j, (MvPolynomial.monomial (Finsupp.single j 1)) (c i j)) =
    ∑ τ : Equiv.Perm (Fin a), ∏ i, c (τ i) i := by
  classical
  rw [Fintype.prod_sum, MvPolynomial.coeff_sum]
  simp_rw [re_prod_mono, MvPolynomial.coeff_monomial]
  change (∑ k : Fin a → Fin a, if re_deg a k = re_deg a id then ∏ i, c i (k i) else 0) = _
  simp_rw [re_deg_iff]
  rw [← Finset.sum_filter]
  refine Finset.sum_bij'
    (fun k hk => (Equiv.ofBijective k (Finset.mem_filter.mp hk).2).symm)
    (fun τ _ => ⇑τ.symm) ?_ ?_ ?_ ?_ ?_
  · intros; exact Finset.mem_univ _
  · intro τ hτ
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, τ.symm.bijective⟩
  · intro k hk
    rfl
  · intro τ hτ
    apply Equiv.symm_bijective.1
    ext i
    rfl
  · intro k hk
    let e := Equiv.ofBijective k (Finset.mem_filter.mp hk).2
    change (∏ i, c i (e i)) = ∏ i, c (e.symm i) i
    simpa only [Equiv.symm_apply_apply] using (e.prod_comp (fun j => c (e.symm j) j))

private noncomputable def re_pol (a : ℕ) (W : Type*) [AddCommGroup W] [Module ℂ W]
    (g : Fin a → W →ₗ[ℂ] ℂ) : SymmetricAlgebra ℂ W →ₗ[ℂ] ℂ :=
  ((a.factorial : ℂ)⁻¹) •
    (MvPolynomial.lcoeff ℂ (re_deg a id)).comp
      (SymmetricAlgebra.lift (∑ j, (g j).smulRight (MvPolynomial.X j))).toLinearMap

private theorem re_pol_mono (a : ℕ) (W : Type*) [AddCommGroup W] [Module ℂ W]
    (g : Fin a → W →ₗ[ℂ] ℂ) (z : Fin a → W) :
    re_pol a W g (symMonomialRaw a W z) =
    (a.factorial : ℂ)⁻¹ * ∑ τ : Equiv.Perm (Fin a), ∏ i, g i (z (τ i)) := by
  classical
  unfold re_pol symMonomialRaw
  simp only [LinearMap.smul_apply, smul_eq_mul, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    map_prod, SymmetricAlgebra.lift_ι_apply, LinearMap.sum_apply, LinearMap.smulRight_apply]
  congr 1
  convert re_coeff a (fun i j => g j (z i)) using 1
  simp [Algebra.smul_def, MvPolynomial.X, MvPolynomial.C_mul_monomial]

private noncomputable def re_permForm (a : ℕ) (W : Type*) [AddCommGroup W] [Module ℂ W]
    (z : Fin a → W) : MultilinearMap ℂ (fun _ : Fin a => W →ₗ[ℂ] ℂ) ℂ :=
  (a.factorial : ℂ)⁻¹ • ∑ τ : Equiv.Perm (Fin a),
    (MultilinearMap.mkPiAlgebra ℂ (Fin a) ℂ).compLinearMap
      (fun i => Module.Dual.eval ℂ W (z (τ i)))

private theorem re_permForm_apply (a : ℕ) (W : Type*) [AddCommGroup W] [Module ℂ W]
    (z : Fin a → W) (g : Fin a → W →ₗ[ℂ] ℂ) :
    re_permForm a W z g = re_pol a W g (symMonomialRaw a W z) := by
  classical
  rw [re_pol_mono]
  simp [re_permForm, MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply]

private theorem re_witness (a : ℕ) (W : Type*) [AddCommGroup W] [Module ℂ W]
    (x : SymPow a W) :
    ∃ T : MultilinearMap ℂ (fun _ : Fin a => W →ₗ[ℂ] ℂ) ℂ,
      (∀ g, T g = re_pol a W g x.val) ∧
      (∀ h, T (fun _ => h) = SymmetricAlgebra.lift h x.val) := by
  classical
  rcases x with ⟨x,hx⟩
  change x ∈ Submodule.span ℂ (Set.range (symMonomialRaw a W)) at hx
  change ∃ T : MultilinearMap ℂ (fun _ : Fin a => W →ₗ[ℂ] ℂ) ℂ,
      (∀ g, T g = re_pol a W g x) ∧ (∀ h, T (fun _ => h) = SymmetricAlgebra.lift h x)
  induction hx using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨z,rfl⟩
    refine ⟨re_permForm a W z, re_permForm_apply a W z, ?_⟩
    intro h
    rw [re_permForm_apply, re_pol_mono]
    have ht (τ : Equiv.Perm (Fin a)) : (∏ i, h (z (τ i))) = ∏ i, h (z i) :=
      Equiv.prod_comp τ (fun j => h (z j))
    simp only [ht, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      nsmul_eq_mul, symMonomialRaw, map_prod, SymmetricAlgebra.lift_ι_apply]
    have hn : (a.factorial : ℂ) ≠ 0 := by exact_mod_cast a.factorial_ne_zero
    field_simp
  | zero => exact ⟨0, by simp, by simp⟩
  | add x y _ _ ix iy =>
    obtain ⟨Tx,hx,dx⟩ := ix
    obtain ⟨Ty,hy,dy⟩ := iy
    exact ⟨Tx + Ty, fun g => by simp [hx, hy], fun h => by simp [dx, dy]⟩
  | smul r x _ ix =>
    obtain ⟨T,ht,dt⟩ := ix
    exact ⟨r • T, fun g => by simp [ht], fun h => by simp [dt]⟩

private noncomputable def re_E (a b : ℕ) (V : Type*) [AddCommGroup V] [Module ℂ V] :
    SymPow a (SymPow b V) →ₗ[ℂ] ((Fin a → (V →ₗ[ℂ] ℂ)) → ℂ) :=
  LinearMap.pi (fun f => (re_pol a (SymPow b V) (fun i => re_ev b V (f i))).comp
    (symPowSubmodule a (SymPow b V)).subtype)

theorem row_evaluation (a b : ℕ) (V : Type u) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] :
    ∃ E : SymPow a (SymPow b V) →ₗ[ℂ] ((Fin a → (V →ₗ[ℂ] ℂ)) → ℂ),
      Function.Injective E ∧
      ∀ (w : Fin a → Fin b → V) (f : Fin a → (V →ₗ[ℂ] ℂ)),
        E (symMonomial a (SymPow b V) (fun i => symMonomial b V (w i))) f =
          (a.factorial : ℂ)⁻¹ * ∑ τ : Equiv.Perm (Fin a),
            ∏ i : Fin a, ∏ j : Fin b, f i (w (τ i) j) := by
  classical
  refine ⟨re_E a b V, ?_, ?_⟩
  · intro x y he
    have hz : re_E a b V (x-y) = 0 := by rw [map_sub, he, sub_self]
    apply sub_eq_zero.mp
    apply Subtype.ext
    apply re_sep
    obtain ⟨T,hm,hd⟩ := re_witness a (SymPow b V) (x-y)
    intro l
    rw [← hd]
    suffices h : T = 0 by simp [h]
    apply MultilinearMap.ext_of_span_eq_top (g := fun {_} => re_ev b V) (fun _ => re_span b V)
    intro f
    rw [hm]
    exact congrFun hz f
  · intro w f
    change re_pol a (SymPow b V) (fun i => re_ev b V (f i))
      (symMonomialRaw a (SymPow b V) (fun i => symMonomial b V (w i))) = _
    rw [re_pol_mono]
    simp [re_ev, symMonomial, symMonomialRaw, SymmetricAlgebra.lift_ι_apply]



end Problem
