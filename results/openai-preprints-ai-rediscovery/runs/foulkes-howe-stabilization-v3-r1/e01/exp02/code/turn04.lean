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


open scoped Pointwise
noncomputable section

private abbrev ORing (a d : ℕ) := MvPolynomial (Fin a × Fin d) ℂ
private def oX {a d : ℕ} (i : Fin a) (j : Fin d) : ORing a d :=
  MvPolynomial.X (i,j)
private def oAtom {a d : ℕ} (i : Fin a) : Option (Fin d) → ORing a d
  | none => 1
  | some j => oX i j
private def oTerm {a d : ℕ} (c : Fin a → Option (Fin d)) (σ : Equiv.Perm (Fin a)) :
    ORing a d := ∏ i, oAtom (σ i) (c i)
private def oCol {a d : ℕ} (c : Fin a → Option (Fin d)) : ORing a d :=
  ∑ σ, oTerm c σ
private def oM (a d : ℕ) : Submodule ℂ (ORing a d) :=
  Submodule.span ℂ (Set.range oCol)
private theorem col_in {a d} (c : Fin a → Option (Fin d)) : oCol c ∈ oM a d :=
  Submodule.subset_span (Set.mem_range_self c)
private theorem col_none (a d : ℕ) :
    oCol (fun _ : Fin a => (none : Option (Fin d))) = (a.factorial : ℂ) • (1 : ORing a d) := by
  simp [oCol, oTerm, oAtom, Fintype.card_perm, Nat.cast_smul_eq_nsmul]
private theorem unit_in (a d : ℕ) : (1 : ORing a d) ∈ oM a d := by
  have h := col_in (d := d) (fun _ : Fin a => none)
  rw [col_none] at h
  simpa [smul_smul, Nat.factorial_ne_zero] using (oM a d).smul_mem (a.factorial : ℂ)⁻¹ h

private def oD {a d} (j : Fin d) : Derivation ℂ (ORing a d) (ORing a d) :=
  MvPolynomial.mkDerivation ℂ (fun p : Fin a × Fin d => oX p.1 p.2 * oX p.1 j)
private def oP (a : ℕ) {d} (j : Fin d) : ORing a d := ∑ i, oX i j

private theorem oDprod {A ι : Type*} [CommRing A] [Algebra ℂ A]
    (D : Derivation ℂ A A) (s : Finset ι) (f g : ι → A)
    (hg : ∀ i, D (f i) = f i * g i) :
    D (∏ i ∈ s, f i) = (∏ i ∈ s, f i) * ∑ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [D.map_one_eq_zero]
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, D.leibniz, ih, hg]
    simp only [smul_eq_mul]
    ring

private theorem term_fill {a d} (c : Fin a → Option (Fin d)) (σ : Equiv.Perm (Fin a))
    (i : Fin a) (j : Fin d) (hi : c i = none) :
    oTerm (Function.update c i (some j)) σ = oTerm c σ * oX (σ i) j := by
  classical
  have he : (fun k => oAtom (σ k) (Function.update c i (some j) k)) =
      Function.update (fun k => oAtom (σ k) (c k)) i (oX (σ i) j) := by
    funext k
    by_cases h : k = i
    · subst k; simp [oAtom]
    · simp [Function.update_of_ne h]
  unfold oTerm
  rw [he, Finset.prod_update_of_mem (Finset.mem_univ _), Finset.sdiff_singleton_eq_erase,
    Finset.prod_erase _ (by simp [hi, oAtom])]
  exact mul_comm _ _

private def oFill {a d} (c : Fin a → Option (Fin d)) (i : Fin a) (j : Fin d) : ORing a d :=
  if c i = none then oCol (Function.update c i (some j)) else 0

private theorem col_recur {a d} (c : Fin a → Option (Fin d)) (j : Fin d) :
    oCol c * oP a j = oD (a := a) j (oCol c) + ∑ i, oFill c i j := by
  classical
  let D := oD (a := a) j
  have step (σ : Equiv.Perm (Fin a)) :
      oTerm c σ * oP a j = D (oTerm c σ) +
        ∑ i, if c i = none then oTerm (Function.update c i (some j)) σ else 0 := by
    let g (i : Fin a) : ORing a d := if c i = none then 0 else oX (σ i) j
    have hg (i : Fin a) : D (oAtom (σ i) (c i)) = oAtom (σ i) (c i) * g i := by
      cases h : c i with
      | none => simp [h, g, oAtom, D.map_one_eq_zero]
      | some k => simp [h, g, oAtom, D, oD, oX, MvPolynomial.mkDerivation_X]
    have hd := oDprod D Finset.univ _ _ hg
    change D (oTerm c σ) = oTerm c σ * ∑ i, g i at hd
    rw [hd, oP, ← Equiv.sum_comp σ (fun i => oX i j), Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : c i = none <;> simp [g, hi, term_fill]
  unfold oCol
  rw [Finset.sum_mul, map_sum, ← Finset.sum_add_distrib] <;> skip
  all_goals try
    simp_rw [step]
    rw [Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : c i = none <;> simp [oFill, hi, oCol]

private theorem fills_in {a d} (c : Fin a → Option (Fin d)) (j : Fin d) :
    (∑ i, oFill c i j) ∈ oM a d := by
  apply Submodule.sum_mem
  intro i _
  by_cases hi : c i = none
  · simpa [oFill, hi] using col_in (Function.update c i (some j))
  · simp [oFill, hi]

private theorem p_in {a d} (j : Fin d) : oP a j ∈ oM a d := by
  let c : Fin a → Option (Fin d) := fun _ => none
  have h := col_recur c j
  have he : oCol c = (a.factorial : ℂ) • (1 : ORing a d) := col_none a d
  rw [he, smul_mul_assoc, one_mul, map_smul, Derivation.map_one_eq_zero, smul_zero, zero_add] at h
  have hm := fills_in c j
  rw [← h] at hm
  simpa [smul_smul, Nat.factorial_ne_zero] using (oM a d).smul_mem (a.factorial : ℂ)⁻¹ hm

private theorem D_col_in {a d} (c : Fin a → Option (Fin d)) (j : Fin d) :
    oD j (oCol c) ∈ oM a d * oM a d := by
  have h := col_recur c j
  rw [← eq_sub_of_add_eq h.symm]
  apply Submodule.sub_mem
  · exact Submodule.mul_mem_mul (col_in c) (p_in j)
  · simpa using Submodule.mul_mem_mul (fills_in c j) (unit_in a d)

end



end Problem
