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


private noncomputable def padRow {b d : ℕ} {U : Type*} {V : Type u}
    [AddCommGroup V] [Module ℂ V] (e : Fin d ⊕ U ≃ Fin b)
    (z : Option (Fin d) → V) (g : U → V) (t : Fin d → Option (Fin d)) :=
  symMonomial b V ((Sum.elim (fun h => z (t h)) g) ∘ e.symm)

private theorem padRow_prod {b d : ℕ} {U : Type*} [Fintype U] {V : Type u}
    [AddCommGroup V] [Module ℂ V] (e : Fin d ⊕ U ≃ Fin b)
    (z : Option (Fin d) → V) (g : U → V) (t : Fin d → Option (Fin d)) :
    (padRow e z g t : SymmetricAlgebra ℂ V) =
      (∏ h, SymmetricAlgebra.ι ℂ V (z (t h))) * (∏ j, SymmetricAlgebra.ι ℂ V (g j)) := by
  classical
  change (∏ j, SymmetricAlgebra.ι ℂ V (Sum.elim (fun h => z (t h)) g (e.symm j))) = _
  rw [← e.prod_comp (fun j => SymmetricAlgebra.ι ℂ V (Sum.elim (fun h => z (t h)) g (e.symm j)))]
  simp [Fintype.prod_sum_type]

private noncomputable def padOut {a b d : ℕ} {U : Type*} {V : Type u}
    [AddCommGroup V] [Module ℂ V] (e : Fin d ⊕ U ≃ Fin b)
    (z : Option (Fin d) → V) (g : U → V) (f : Fin a → Fin d → Option (Fin d)) :=
  symMonomial a (SymPow b V) (fun i => padRow e z g (f i))

private theorem pad_cancel {M : Type*} [AddCommGroup M] [Module ℂ M]
    (H : Submodule ℂ M) {c : ℂ} (hc : c ≠ 0) {y : M} (h : c • y ∈ H) : y ∈ H := by
  simpa [smul_smul, hc] using H.smul_mem c⁻¹ h

private theorem pad_restr_sum {b d : ℕ} {U A M : Type*} [Fintype U] [Fintype A]
    [AddCommMonoid M] (e : Fin d ⊕ U ≃ Fin b) (T : (Fin d → A) → M) :
    (∑ σ : Fin b → A, T (fun h => σ (e (.inl h)))) =
      Fintype.card (U → A) • ∑ τ, T τ := by
  classical
  let E := (Equiv.piCongrLeft (fun _ : Fin b => A) e).symm.trans
    (Equiv.sumPiEquivProdPi (fun _ : Fin d ⊕ U => A))
  calc
    _ = ∑ p : (Fin d → A) × (U → A), T p.1 := E.sum_comp (fun p => T p.1)
    _ = _ := by rw [Fintype.sum_prod_type, Finset.sum_comm]; simp

private theorem pad_columns_range {a b d : ℕ} {U : Type*} [Fintype U] {V : Type u}
    [AddCommGroup V] [Module ℂ V] (e : Fin d ⊕ U ≃ Fin b)
    (z : Option (Fin d) → V) (g : U → V)
    (μ : SymPow b (SymPow a V) →ₗ[ℂ] SymPow a (SymPow b V))
    (hμ : IsCanonicalMap a b V μ) (C : Fin d → Fin a → Option (Fin d)) :
    (∑ τ : Fin d → Equiv.Perm (Fin a), padOut e z g (fun i h => C h ((τ h) i))) ∈
      LinearMap.range μ := by
  classical
  let A := Equiv.Perm (Fin a)
  let v : Fin b → Fin a → V := fun j =>
    Sum.elim (fun h i => z (C h i)) (fun t _ => g t) (e.symm j)
  let T : (Fin d → A) → SymPow a (SymPow b V) :=
    fun τ => padOut e z g (fun i h => C h ((τ h) i))
  have hcan : canonicalFormula a b V v ∈ LinearMap.range μ := ⟨_, hμ v⟩
  have heq (σ : Fin b → A) :
      symMonomial a (SymPow b V) (fun i => symMonomial b V (fun j => v j ((σ j) i))) =
        T (fun h => σ (e (.inl h))) := by
    apply congrArg (symMonomial a (SymPow b V))
    funext i
    apply congrArg (symMonomial b V)
    funext j
    obtain ⟨j, rfl⟩ := e.surjective j
    cases j <;> simp [v, Function.comp_def]
  unfold canonicalFormula at hcan
  simp_rw [heq] at hcan
  rw [pad_restr_sum] at hcan
  have h1 := pad_cancel _ (by positivity : ((a.factorial : ℂ) ^ b)⁻¹ ≠ 0) hcan
  have hn : (Fintype.card (U → A) : ℂ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos (α := U → Equiv.Perm (Fin a))).ne'
  apply pad_cancel _ hn
  simpa only [Nat.cast_smul_eq_nsmul] using h1

private theorem pad_active_prod {a d b : ℕ} (J : Finset (Fin b))
    (L : Fin d ≃ Fin a × ↥J) {M : Type*} [CommMonoid M]
    (x : Fin a → Fin b → M) (w : M) (k : Fin a) :
    (∏ h : Fin d, if k = (L h).1 then x (L h).1 (L h).2 else w) =
      (∏ j : ↥J, x k j) * w ^ ((a-1) * J.card) := by
  classical
  rw [show (∏ h : Fin d, if k = (L h).1 then x (L h).1 (L h).2 else w) =
    ∏ p : Fin a × ↥J, (if k = p.1 then x p.1 p.2 else w) from
    L.prod_comp (fun p => if k = p.1 then x p.1 p.2 else w)]
  rw [Fintype.prod_prod_type, ← Finset.prod_erase_mul _ _ (Finset.mem_univ k)]
  have he : (∏ i ∈ Finset.univ.erase k, ∏ j : ↥J, if k = i then x i j else w) =
      ∏ _i ∈ (Finset.univ : Finset (Fin a)).erase k, w ^ J.card := by
    apply Finset.prod_congr rfl
    intro i hi
    simp [Ne.symm (Finset.mem_erase.mp hi).1]
  rw [he]
  simp [Finset.card_erase_of_mem, ← pow_mul, Nat.mul_comm, mul_comm]

private theorem pad_basisTest {α : Type*} (p : α →₀ ℕ) :
    MvPolynomial.basisMonomials α ℂ p = MvPolynomial.monomial p 1 := by
  first | rfl | simp [MvPolynomial.basisMonomials] | exact?

#check Equiv.sumCompl_apply_inl
#check Equiv.sumCompl_apply_inr
#check Finset.prod_union
#check Finset.prod_attach
#check Finset.prod_erase_mul
#check Finset.disjoint_of_subset_right
#check Fintype.card_coe
#check Fintype.sum_equiv
#check Submodule.span_le



end Problem
