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


private noncomputable def padExp {a d : ℕ} (i : Fin a) :
    Option (Fin d) → (Fin a × Fin d →₀ ℕ)
  | none => 0
  | some j => Finsupp.single (i,j) 1

private noncomputable def padIndex {a d : ℕ}
    (f : Fin a → Fin d → Option (Fin d)) : Fin a × Fin d →₀ ℕ :=
  ∑ i, ∑ h, padExp i (f i h)

private def padCount {d : ℕ} (t : Fin d → Option (Fin d)) (o : Option (Fin d)) :=
  (Finset.univ.filter (fun h => t h = o)).card

private theorem padIndex_apply {a d : ℕ} (f : Fin a → Fin d → Option (Fin d))
    (i : Fin a) (j : Fin d) : padIndex f (i,j) = padCount (f i) (some j) := by
  classical
  have he (k : Fin a) (o : Option (Fin d)) :
      padExp k o (i,j) = if k = i then (if o = some j then 1 else 0) else 0 := by
    cases o with
    | none => simp [padExp]
    | some l =>
      by_cases hk : k = i <;> by_cases hl : l = j <;>
        simp [padExp, Finsupp.single_apply, hk, hl]
  simp only [padIndex, Finsupp.finsetSum_apply, he]
  simp [← Finset.ite_sum_zero_left, padCount, Finset.card_filter]

private theorem padCount_total {d : ℕ} (t : Fin d → Option (Fin d)) :
    ∑ o, padCount t o = d := by
  classical
  simpa [padCount, Finset.card_eq_sum_ones] using
    (Finset.sum_fiberwise (s := (Finset.univ : Finset (Fin d))) t (fun _ => (1 : ℕ)))

private theorem padCount_eq {a d : ℕ} {f g : Fin a → Fin d → Option (Fin d)}
    (hfg : padIndex f = padIndex g) (i : Fin a) (o : Option (Fin d)) :
    padCount (f i) o = padCount (g i) o := by
  classical
  have h (j : Fin d) : padCount (f i) (some j) = padCount (g i) (some j) := by
    simpa only [padIndex_apply] using congrArg (fun p : Fin a × Fin d →₀ ℕ => p (i,j)) hfg
  cases o with
  | some j => exact h j
  | none =>
    have hf := padCount_total (f i)
    have hg := padCount_total (g i)
    rw [Fintype.sum_option] at hf hg
    simp_rw [h] at hf
    omega

private theorem padProd_eq {a d : ℕ} {f g : Fin a → Fin d → Option (Fin d)}
    (hfg : padIndex f = padIndex g) (i : Fin a)
    {M : Type*} [CommMonoid M] (z : Option (Fin d) → M) :
    ∏ h, z (f i h) = ∏ h, z (g i h) := by
  classical
  have fac (t : Fin d → Option (Fin d)) :
      ∏ h, z (t h) = ∏ o, z o ^ padCount t o := by
    rw [← Finset.prod_fiberwise (s := Finset.univ) t (fun h => z (t h))]
    apply Finset.prod_congr rfl
    intro o _
    calc
      _ = ∏ h ∈ Finset.univ.filter (fun h => t h = o), z o := by
        apply Finset.prod_congr rfl
        intro h hh
        rw [(Finset.mem_filter.mp hh).2]
      _ = _ := by simp [padCount]
  rw [fac, fac]
  simp_rw [padCount_eq hfg i]

private noncomputable def padWordMap {a d : ℕ} {M : Type*} [AddCommGroup M] [Module ℂ M]
    (F : (Fin a → Fin d → Option (Fin d)) → M) :
    MvPolynomial (Fin a × Fin d) ℂ →ₗ[ℂ] M := by
  classical
  exact Finsupp.linearCombination ℂ (fun p =>
    if h : ∃ f, padIndex f = p then F h.choose else 0)

private theorem padWordMap_spec {a d : ℕ} {M : Type*} [AddCommGroup M] [Module ℂ M]
    (F : (Fin a → Fin d → Option (Fin d)) → M)
    (hF : ∀ f g, padIndex f = padIndex g → F f = F g)
    (f : Fin a → Fin d → Option (Fin d)) :
    padWordMap F (MvPolynomial.monomial (padIndex f) 1) = F f := by
  classical
  have h : ∃ g, padIndex g = padIndex f := ⟨f, rfl⟩
  unfold padWordMap
  change Finsupp.linearCombination ℂ _ (Finsupp.single _ 1) = _
  rw [Finsupp.linearCombination_single, one_smul, dif_pos h]
  exact hF _ _ h.choose_spec

#check Finset.ite_sum_zero_left
#check Finset.sum_ite_irrel
#check Fintype.prod_sum_type
#check Fintype.sum_option
#check MvPolynomial.prod_X
#check MvPolynomial.prod_monomial
#check Equiv.sumCompl
#check Equiv.Set.union
#check Finset.sum_equiv
#check Equiv.invPerm
#check Equiv.permInv



end Problem
