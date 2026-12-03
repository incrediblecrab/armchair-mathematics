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


noncomputable def monoML (n : ℕ) (V : Type u) [AddCommGroup V] [Module ℂ V] :
    MultilinearMap ℂ (fun _ : Fin n => V) (SymPow n V) :=
  ((MultilinearMap.mkPiAlgebra ℂ (Fin n) (SymmetricAlgebra ℂ V)).compLinearMap
    (fun _ => SymmetricAlgebra.ι ℂ V)).codRestrict (symPowSubmodule n V)
    (fun v => (symMonomial n V v).property)

theorem monoML_apply (n : ℕ) (V : Type u) [AddCommGroup V] [Module ℂ V] (v : Fin n → V) :
    monoML n V v = symMonomial n V v := rfl

theorem mono_span (n : ℕ) (V : Type u) [AddCommGroup V] [Module ℂ V] :
    Submodule.span ℂ (Set.range (symMonomial n V)) = ⊤ := by
  apply Submodule.map_injective_of_injective (f := (symPowSubmodule n V).subtype)
    Subtype.val_injective
  rw [Submodule.map_span, Submodule.map_subtype_top, ← Set.range_comp]
  rfl

theorem mono_ext {n : ℕ} {V : Type u} [AddCommGroup V] [Module ℂ V]
    {W : Type*} [AddCommMonoid W] [Module ℂ W]
    {f g : SymPow n V →ₗ[ℂ] W}
    (h : ∀ v, f (symMonomial n V v) = g (symMonomial n V v)) : f = g := by
  apply LinearMap.ext
  intro x
  have hx : x ∈ Submodule.span ℂ (Set.range (symMonomial n V)) := by rw [mono_span]; trivial
  induction hx using Submodule.span_induction with
  | mem x hx => obtain ⟨v, rfl⟩ := hx; exact h v
  | zero => simp
  | add x y _ _ hx hy => simp only [map_add, hx, hy]
  | smul c x _ hx => simp only [map_smul, hx]

theorem canonical_unique {a b : ℕ} {V : Type u} [AddCommGroup V] [Module ℂ V]
    {μ ν : SymPow b (SymPow a V) →ₗ[ℂ] SymPow a (SymPow b V)}
    (hm : IsCanonicalMap a b V μ) (hn : IsCanonicalMap a b V ν) : μ = ν := by
  let m := monoML b (SymPow a V)
  have he : μ.compMultilinearMap m = ν.compMultilinearMap m := by
    apply MultilinearMap.ext_of_span_eq_top (g := fun ⦃_ : Fin b⦄ v => symMonomial a V v)
      (fun _ => mono_span a V)
    intro j
    exact (hm j).trans (hn j).symm
  apply mono_ext
  intro x
  exact congrArg (fun (t : MultilinearMap ℂ (fun _ : Fin b => SymPow a V) _) => t x) he

abbrev RowT (a : ℕ) (V : Type u) [AddCommGroup V] [Module ℂ V] :=
  PiTensorProduct ℂ (fun _ : Fin a => SymmetricAlgebra ℂ V)

theorem rowT_prod {a : ℕ} {V : Type u} [AddCommGroup V] [Module ℂ V]
    {J : Type*} (s : Finset J) (f : J → Fin a → SymmetricAlgebra ℂ V) :
    (∏ j ∈ s, PiTensorProduct.tprod ℂ (f j)) =
      PiTensorProduct.tprod ℂ (fun i => ∏ j ∈ s, f j i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact PiTensorProduct.one_def
  | @insert j s hj ih =>
    simp only [Finset.prod_insert hj, ih, PiTensorProduct.tprod_mul_tprod, Pi.mul_def]

theorem row_const_smul {b : ℕ} {A : Type*} [CommSemiring A] [Algebra ℂ A]
    (c : ℂ) (f : Fin b → A) : (∏ j, c • f j) = c ^ b • ∏ j, f j := by
  simpa only [MultilinearMap.mkPiAlgebra_apply, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin] using
    (MultilinearMap.mkPiAlgebra ℂ (Fin b) A).map_smul_univ (fun _ => c) f

theorem canonical_of_column (a b : ℕ) (V : Type u) [AddCommGroup V] [Module ℂ V]
    (q : SymPow a V →ₗ[ℂ] RowT a V)
    (hq : ∀ v, q (symMonomial a V v) =
      (a.factorial : ℂ)⁻¹ • ∑ σ : Equiv.Perm (Fin a),
        PiTensorProduct.tprod ℂ (fun i => SymmetricAlgebra.ι ℂ V (v (σ i)))) :
    ∃! μ : SymPow b (SymPow a V) →ₗ[ℂ] SymPow a (SymPow b V), IsCanonicalMap a b V μ := by
  classical
  let p := symPowSubmodule b V
  obtain ⟨r, hr⟩ := p.exists_isCompl
  let proj := p.projectionOnto r hr
  let out : RowT a V →ₗ[ℂ] SymPow a (SymPow b V) :=
    PiTensorProduct.lift ((monoML a (SymPow b V)).compLinearMap (fun _ => proj))
  let μ := out.comp ((SymmetricAlgebra.lift q).toLinearMap.comp (symPowSubmodule b (SymPow a V)).subtype)
  suffices hμ : IsCanonicalMap a b V μ from ⟨μ, hμ, fun ν hν => canonical_unique hν hμ⟩
  intro v
  change out ((SymmetricAlgebra.lift q) (∏ j, SymmetricAlgebra.ι ℂ (SymPow a V)
    (symMonomial a V (v j)))) = _
  rw [map_prod]
  simp only [SymmetricAlgebra.lift_ι_apply, hq]
  let T (j : Fin b) (σ : Equiv.Perm (Fin a)) : RowT a V :=
    PiTensorProduct.tprod ℂ (fun i => SymmetricAlgebra.ι ℂ V (v j (σ i)))
  change out (∏ j, (a.factorial : ℂ)⁻¹ • ∑ σ, T j σ) = _
  rw [row_const_smul (a.factorial : ℂ)⁻¹ (fun j => ∑ σ, T j σ),
    Fintype.prod_sum T, map_smul, map_sum, inv_pow]
  unfold canonicalFormula
  apply congrArg (fun z : SymPow a (SymPow b V) => ((a.factorial : ℂ) ^ b)⁻¹ • z)
  apply Finset.sum_congr rfl
  intro σ _
  dsimp only [T, out]
  rw [rowT_prod, PiTensorProduct.lift.tprod]
  change monoML a (SymPow b V) (fun i => proj (symMonomialRaw b V (fun j => v j (σ j i)))) = _
  rw [monoML_apply]
  apply congrArg (symMonomial a (SymPow b V))
  funext i
  exact Submodule.linearProjOfIsCompl_apply_left hr (symMonomial b V (fun j => v j (σ j i)))

noncomputable def peel (V : Type u) [AddCommGroup V] [Module ℂ V] :
    SymmetricAlgebra ℂ V →ₗ[ℂ] SymmetricAlgebra ℂ V :=
  LinearMap.id - (Algebra.linearMap ℂ _).comp
    (SymmetricAlgebra.lift (0 : V →ₗ[ℂ] ℂ)).toLinearMap

@[simp] theorem peel_one (V : Type u) [AddCommGroup V] [Module ℂ V] :
    peel V 1 = 0 := by simp [peel]

@[simp] theorem peel_ι {V : Type u} [AddCommGroup V] [Module ℂ V] (v : V) :
    peel V (SymmetricAlgebra.ι ℂ V v) = SymmetricAlgebra.ι ℂ V v := by
  simp [peel, SymmetricAlgebra.lift_ι_apply]

noncomputable def colDelta (a : ℕ) (V : Type u) [AddCommGroup V] [Module ℂ V] :
    SymmetricAlgebra ℂ V →ₐ[ℂ] RowT a V :=
  SymmetricAlgebra.lift (∑ i : Fin a,
    (PiTensorProduct.singleAlgHom (R := ℂ) (A := fun _ : Fin a => SymmetricAlgebra ℂ V) i).toLinearMap.comp
      (SymmetricAlgebra.ι ℂ V))

theorem colDelta_mono (a : ℕ) (V : Type u) [AddCommGroup V] [Module ℂ V] (v : Fin a → V) :
    colDelta a V (symMonomialRaw a V v) =
      ∑ f : Fin a → Fin a, PiTensorProduct.tprod ℂ (fun i =>
        ∏ j, if i = f j then SymmetricAlgebra.ι ℂ V (v j) else 1) := by
  classical
  rw [symMonomialRaw, map_prod]
  simp only [colDelta, SymmetricAlgebra.lift_ι_apply, LinearMap.sum_apply, LinearMap.comp_apply,
    AlgHom.toLinearMap_apply, PiTensorProduct.singleAlgHom_apply, Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro f _
  rw [rowT_prod]
  apply congrArg (fun x : Fin a → SymmetricAlgebra ℂ V => PiTensorProduct.tprod ℂ x)
  funext i
  apply Finset.prod_congr rfl
  intro j _
  by_cases h : i = f j
  · subst i; simp
  · change Function.update (1 : Fin a → SymmetricAlgebra ℂ V) (f j)
        (SymmetricAlgebra.ι ℂ V (v j)) i = _
    simp [Function.update, h, Ne.symm h]

theorem sum_good_assignments {a : ℕ} {A : Type*} [AddCommMonoid A]
    (g : (Fin a → Fin a) → A) (hz : ∀ f, ¬ Function.Bijective f → g f = 0) :
    ∑ f, g f = ∑ σ : Equiv.Perm (Fin a), g σ.symm := by
  classical
  let B := {f : Fin a → Fin a // Function.Bijective f}
  let e : Equiv.Perm (Fin a) ≃ B :=
    { toFun := fun σ => ⟨σ.symm, σ.symm.bijective⟩
      invFun := fun f => (Equiv.ofBijective f.val f.property).symm
      left_inv := fun σ => by ext i; simp
      right_inv := fun f => by apply Subtype.ext; rfl }
  calc
    _ = ∑ f ∈ Finset.univ.filter Function.Bijective, g f := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro f _ hf
      exact hz f (by simpa using hf)
    _ = ∑ f : B, g f.val := Finset.sum_subtype _ (by simp) _
    _ = _ := (e.sum_comp (fun f : B => g f.val)).symm

theorem column_exists (a : ℕ) (V : Type u) [AddCommGroup V] [Module ℂ V] :
    ∃ q : SymPow a V →ₗ[ℂ] RowT a V, ∀ v, q (symMonomial a V v) =
      (a.factorial : ℂ)⁻¹ • ∑ σ : Equiv.Perm (Fin a),
        PiTensorProduct.tprod ℂ (fun i => SymmetricAlgebra.ι ℂ V (v (σ i))) := by
  classical
  let cut : RowT a V →ₗ[ℂ] RowT a V := PiTensorProduct.map (fun _ => peel V)
  refine ⟨(a.factorial : ℂ)⁻¹ • cut.comp ((colDelta a V).toLinearMap.comp
    (symPowSubmodule a V).subtype), ?_⟩
  intro v
  change (a.factorial : ℂ)⁻¹ • cut (colDelta a V (symMonomialRaw a V v)) = _
  apply congrArg (fun z : RowT a V => (a.factorial : ℂ)⁻¹ • z)
  rw [colDelta_mono, map_sum]
  let g (f : Fin a → Fin a) : RowT a V := PiTensorProduct.tprod ℂ (fun i =>
    peel V (∏ j, if i = f j then SymmetricAlgebra.ι ℂ V (v j) else 1))
  trans ∑ f, g f
  · apply Finset.sum_congr rfl
    intro f _
    first
    | exact PiTensorProduct.map_tprod _ _
    | solve | simp [cut, g, PiTensorProduct.map, PiTensorProduct.lift.tprod]
  have hz (f : Fin a → Fin a) (hf : ¬ Function.Bijective f) : g f = 0 := by
    have hn : ¬ Function.Surjective f := fun hs => hf (Finite.surjective_iff_bijective.mp hs)
    obtain ⟨i, hi⟩ : ∃ i, ∀ j, f j ≠ i := by simpa [Function.Surjective] using hn
    dsimp only [g]
    apply MultilinearMap.map_coord_zero _ i
    simp [fun j => Ne.symm (hi j)]
  rw [sum_good_assignments g hz]
  apply Finset.sum_congr rfl
  intro σ _
  apply congrArg (fun x : Fin a → SymmetricAlgebra ℂ V => PiTensorProduct.tprod ℂ x)
  funext i
  show peel V (∏ j, if i = σ.symm j then SymmetricAlgebra.ι ℂ V (v j) else 1) = _
  rw [Finset.prod_eq_single (σ i)]
  · simp
  · intro j _ hj
    have h : i ≠ σ.symm j := fun he => hj (by simpa using (congrArg σ he).symm)
    simp [h]
  · simp

theorem canonical_exists_unique (a b : ℕ) (V : Type u) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] :
    ∃! μ : SymPow b (SymPow a V) →ₗ[ℂ] SymPow a (SymPow b V),
      IsCanonicalMap a b V μ := by
  obtain ⟨q, hq⟩ := column_exists a V
  exact canonical_of_column a b V q hq



end Problem
