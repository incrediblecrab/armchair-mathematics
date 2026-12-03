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


universe v

theorem symPow_induction {n : ℕ} {V : Type u} [AddCommGroup V] [Module ℂ V]
    (Q : SymPow n V → Prop) (hgen : ∀ v, Q (symMonomial n V v))
    (hzero : Q 0) (hadd : ∀ x y, Q x → Q y → Q (x + y))
    (hsmul : ∀ (c : ℂ) x, Q x → Q (c • x)) : ∀ x, Q x := by
  rintro ⟨x, hx⟩
  change x ∈ Submodule.span ℂ (Set.range (symMonomialRaw n V)) at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v, rfl⟩ := hx
    exact hgen v
  | zero => exact hzero
  | add x y hx hy ihx ihy => exact hadd ⟨x, hx⟩ ⟨y, hy⟩ ihx ihy
  | smul c x hx ih => exact hsmul c ⟨x, hx⟩ ih

theorem symPow_tuple_induction {m n : ℕ} {V : Type u} [AddCommGroup V] [Module ℂ V]
    (Q : (Fin m → SymPow n V) → Prop)
    (hgen : ∀ v : Fin m → Fin n → V, Q (fun i => symMonomial n V (v i)))
    (hzero : ∀ x i, Q (Function.update x i 0))
    (hadd : ∀ x i y z, Q (Function.update x i y) → Q (Function.update x i z) →
      Q (Function.update x i (y + z)))
    (hsmul : ∀ x i (c : ℂ) y, Q (Function.update x i y) →
      Q (Function.update x i (c • y))) : ∀ x, Q x := by
  classical
  suffices H : ∀ (s : Finset (Fin m)) (x : Fin m → SymPow n V),
      (∀ i, i ∉ s → ∃ v, x i = symMonomial n V v) → Q x by
    exact fun x => H Finset.univ x (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro x hx
    choose v hv using fun i => hx i (by simp)
    rw [show x = (fun i => symMonomial n V (v i)) from funext hv]
    exact hgen v
  | @insert i s hi ih =>
    intro x hx
    suffices H : ∀ t, Q (Function.update x i t) by simpa using H (x i)
    apply symPow_induction _ _ (hzero x i) (hadd x i) (hsmul x i)
    intro v
    apply ih
    intro j hj
    by_cases h : j = i
    · subst j
      exact ⟨v, by simp⟩
    · simpa [Function.update_of_ne h] using hx j (by simp [h, hj])

noncomputable def symMonomialML (n : ℕ) (V : Type u) [AddCommGroup V] [Module ℂ V] :
    MultilinearMap ℂ (fun _ : Fin n => V) (SymPow n V) :=
  ((MultilinearMap.mkPiAlgebra ℂ (Fin n) (SymmetricAlgebra ℂ V)).compLinearMap
    (fun _ => SymmetricAlgebra.ι ℂ V)).codRestrict (symPowSubmodule n V)
      (fun x => (symMonomial n V x).property)

theorem nested_ext {a b : ℕ} {V : Type u} [AddCommGroup V] [Module ℂ V]
    {W : Type v} [AddCommGroup W] [Module ℂ W]
    {F G : SymPow b (SymPow a V) →ₗ[ℂ] W}
    (h : ∀ x : Fin b → Fin a → V,
      F (symMonomial b (SymPow a V) (fun j => symMonomial a V (x j))) =
      G (symMonomial b (SymPow a V) (fun j => symMonomial a V (x j)))) : F = G := by
  apply LinearMap.ext
  apply symPow_induction (fun z => F z = G z)
  · let M := symMonomialML b (SymPow a V)
    change ∀ x, F (M x) = G (M x)
    apply symPow_tuple_induction
    · exact h
    · intro x i
      simp only [M.map_update_zero, map_zero]
    · intro x i y z hy hz
      simp only [M.map_update_add, map_add, hy, hz]
    · intro x i c y hy
      simp only [M.map_update_smul, map_smul, hy]
  · simp
  · intro x y hx hy
    simp [hx, hy]
  · intro c x hx
    simp [hx]

theorem canonical_unique {a b : ℕ} {V : Type u} [AddCommGroup V] [Module ℂ V]
    {μ ν : SymPow b (SymPow a V) →ₗ[ℂ] SymPow a (SymPow b V)}
    (hμ : IsCanonicalMap a b V μ) (hν : IsCanonicalMap a b V ν) : μ = ν :=
  nested_ext fun x => (hμ x).trans (hν x).symm

section Map

variable {V : Type u} {W : Type v} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]

noncomputable def rawMap (f : V →ₗ[ℂ] W) :
    SymmetricAlgebra ℂ V →ₐ[ℂ] SymmetricAlgebra ℂ W :=
  SymmetricAlgebra.lift ((SymmetricAlgebra.ι ℂ W).comp f)

theorem rawMap_gen (n : ℕ) (f : V →ₗ[ℂ] W) (x : Fin n → V) :
    rawMap f (symMonomialRaw n V x) = symMonomialRaw n W (fun i => f (x i)) := by
  simp [rawMap, symMonomialRaw, SymmetricAlgebra.lift_ι_apply]

noncomputable def symPowMap (n : ℕ) (f : V →ₗ[ℂ] W) : SymPow n V →ₗ[ℂ] SymPow n W :=
  ((rawMap f).toLinearMap.comp (symPowSubmodule n V).subtype).codRestrict _ (by
    apply symPow_induction (fun x => rawMap f x.val ∈ symPowSubmodule n W)
    · intro x
      change rawMap f (symMonomialRaw n V x) ∈ _
      rw [rawMap_gen]
      exact (symMonomial n W _).property
    · change rawMap f 0 ∈ _
      simp
    · intro x y hx hy
      change rawMap f (x.val + y.val) ∈ _
      exact (map_add (rawMap f) _ _).symm ▸ (symPowSubmodule n W).add_mem hx hy
    · intro c x hx
      change rawMap f (c • x.val) ∈ _
      rw [map_smul]
      exact (symPowSubmodule n W).smul_mem c hx)

theorem symPowMap_gen (n : ℕ) (f : V →ₗ[ℂ] W) (x : Fin n → V) :
    symPowMap n f (symMonomial n V x) = symMonomial n W (fun i => f (x i)) :=
  Subtype.ext (rawMap_gen n f x)

theorem canonical_natural {a b : ℕ} (f : V →ₗ[ℂ] W)
    {μ : SymPow b (SymPow a V) →ₗ[ℂ] SymPow a (SymPow b V)}
    {ν : SymPow b (SymPow a W) →ₗ[ℂ] SymPow a (SymPow b W)}
    (hμ : IsCanonicalMap a b V μ) (hν : IsCanonicalMap a b W ν) :
    (symPowMap a (symPowMap b f)).comp μ = ν.comp (symPowMap b (symPowMap a f)) := by
  apply nested_ext
  intro x
  simp only [LinearMap.comp_apply, hμ x, symPowMap_gen]
  rw [hν (fun j i => f (x j i))]
  simp only [canonicalFormula, map_smul, map_sum, symPowMap_gen]

end Map

#check Finset.sum_fiberwise_of_maps_to
#check Finset.sum_fiberwise
#check Finset.prod_sum
#check Finset.prod_univ_sum
#check Fintype.prod_sum
#check Finset.sum_subset_zero_on_sdiff
#check Finset.sum_filter
#check Finset.piFinset
#check Finset.mem_piFinset
#check Equiv.Perm.prod_comp
#check Fintype.bijective_iff_surjective_and_card
#check Finite.surjective_iff_bijective
#check Finset.strongInductionOn



end Problem
