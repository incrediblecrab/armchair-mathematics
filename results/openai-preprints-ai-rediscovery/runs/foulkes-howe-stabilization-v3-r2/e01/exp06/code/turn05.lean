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


private theorem raw_powers_force_products (n : ℕ) (V : Type u) [AddCommGroup V] [Module ℂ V]
    (P₀ : Submodule ℂ (SymmetricAlgebra ℂ V))
    (hp : ∀ y : V, symMonomialRaw n V (fun _ => y) ∈ P₀)
    (v : Fin n → V) : symMonomialRaw n V v ∈ P₀ := by
  classical
  let supp (f : Fin n → Fin n) := Finset.univ.image f
  let term (f : Fin n → Fin n) := symMonomialRaw n V (fun i => v (f i))
  let H (T : Finset (Fin n)) :=
    ∑ f : Fin n → Fin n, if supp f = T then term f else 0
  have hsupp (f : Fin n → Fin n) (T : Finset (Fin n)) :
      supp f ⊆ T ↔ ∀ i, f i ∈ T := by simp [supp, Finset.image_subset_iff]
  have hcum (T : Finset (Fin n)) :
      ∑ S ∈ T.powerset, H S = symMonomialRaw n V (fun _ => ∑ j ∈ T, v j) := by
    let z (j : Fin n) := if j ∈ T then SymmetricAlgebra.ι ℂ V (v j) else 0
    have hz : SymmetricAlgebra.ι ℂ V (∑ j ∈ T, v j) = ∑ j, z j := by
      rw [map_sum, ← Finset.sum_subset (s₁ := T) (s₂ := Finset.univ) (f := z)
        (Finset.subset_univ _) (by intro j _ hj; simp [z, hj])]
      exact Finset.sum_congr rfl (fun j hj => by simp [z, hj])
    change (∑ S ∈ T.powerset, ∑ f : Fin n → Fin n, if supp f = S then term f else 0) =
      ∏ _i : Fin n, SymmetricAlgebra.ι ℂ V (∑ j ∈ T, v j)
    rw [hz, Fintype.prod_sum (fun (_i j : Fin n) => z j), Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro f _
    by_cases h : supp f ⊆ T
    · simp [Finset.mem_powerset, h, z, (hsupp f T).mp h, term, symMonomialRaw]
    · obtain ⟨i, hi⟩ : ∃ i, f i ∉ T := by simpa [hsupp] using h
      have hzero : (∏ i, z (f i)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (by simp [z, hi])
      simp [Finset.mem_powerset, h, hzero]
  have hH (T : Finset (Fin n)) : H T ∈ P₀ := by
    induction T using Finset.strongInductionOn with
    | _ T ih =>
      have hfull : (∑ S ∈ T.powerset, H S) ∈ P₀ := by rw [hcum]; apply hp
      have hrest : (∑ S ∈ T.powerset.erase T, H S) ∈ P₀ := by
        apply P₀.sum_mem
        intro S hS
        obtain ⟨hne, hsub⟩ := Finset.mem_erase.mp hS
        exact ih S (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.mem_powerset.mp hsub, hne⟩)
      have heq : H T = (∑ S ∈ T.powerset, H S) - ∑ S ∈ T.powerset.erase T, H S := by
        rw [← Finset.sum_erase_add _ H (show T ∈ T.powerset by simp)]
        abel
      exact heq.symm ▸ P₀.sub_mem hfull hrest
  let F := Finset.univ.filter (fun f : Fin n → Fin n => supp f = Finset.univ)
  have hid : (id : Fin n → Fin n) ∈ F := by simp [F, supp]
  have hc : (F.card : ℂ) ≠ 0 := by exact_mod_cast (Finset.card_ne_zero.mpr ⟨_, hid⟩)
  have ho : H Finset.univ = (F.card : ℂ) • symMonomialRaw n V v := by
    change (∑ f : Fin n → Fin n, if supp f = Finset.univ then term f else 0) = _
    rw [← Finset.sum_filter]
    change (∑ f ∈ F, term f) = _
    calc
      _ = ∑ _f ∈ F, symMonomialRaw n V v := by
        apply Finset.sum_congr rfl
        intro f hf
        have hsur : Function.Surjective f := by
          intro j
          have hj : j ∈ supp f := by rw [(Finset.mem_filter.mp hf).2]; exact Finset.mem_univ j
          obtain ⟨i, _, he⟩ := Finset.mem_image.mp hj
          exact ⟨i, he⟩
        exact (Equiv.ofBijective f (Finite.surjective_iff_bijective.mp hsur)).prod_comp
          (fun i => SymmetricAlgebra.ι ℂ V (v i))
      _ = _ := by simp [Algebra.smul_def]
  exact (P₀.smul_mem_iff hc).mp (ho ▸ hH Finset.univ)

private theorem monomials_force_top (n : ℕ) (V : Type u) [AddCommGroup V] [Module ℂ V]
    (Q : Submodule ℂ (SymPow n V)) (hq : ∀ v, symMonomial n V v ∈ Q) : Q = ⊤ := by
  have hp : symPowSubmodule n V ≤ Q.map (symPowSubmodule n V).subtype :=
    Submodule.span_le.mpr (by
      rintro _ ⟨v, rfl⟩
      exact ⟨symMonomial n V v, hq v, rfl⟩)
  apply top_unique
  intro x _
  obtain ⟨y, hy, he⟩ := hp x.property
  exact (Subtype.ext he : y = x) ▸ hy

private theorem powers_force_top (n : ℕ) (V : Type u) [AddCommGroup V] [Module ℂ V]
    (Q : Submodule ℂ (SymPow n V))
    (hq : ∀ y : V, symMonomial n V (fun _ => y) ∈ Q) : Q = ⊤ := by
  apply monomials_force_top
  intro v
  obtain ⟨z, hz, he⟩ := raw_powers_force_products n V (Q.map (symPowSubmodule n V).subtype)
    (fun y => ⟨symMonomial n V (fun _ => y), hq y, rfl⟩) v
  exact (Subtype.ext he : z = symMonomial n V v) ▸ hz

private noncomputable def assembly_monomialML (n : ℕ) (V : Type u)
    [AddCommGroup V] [Module ℂ V] :
    MultilinearMap ℂ (fun _ : Fin n => V) (SymPow n V) :=
  (((MultilinearMap.mkPiAlgebra ℂ (Fin n) (SymmetricAlgebra ℂ V)).compLinearMap
    (fun _ => SymmetricAlgebra.ι ℂ V))).codRestrict (symPowSubmodule n V)
    (fun v => (symMonomial n V v).property)

private theorem assembly_multilinear_mem {n : ℕ} {W U : Type*}
    [AddCommGroup W] [Module ℂ W] [AddCommGroup U] [Module ℂ U]
    (M : MultilinearMap ℂ (fun _ : Fin n => W) U) (s : Set W)
    (hs : Submodule.span ℂ s = ⊤) (Q : Submodule ℂ U)
    (hq : ∀ w : Fin n → W, (∀ i, w i ∈ s) → M w ∈ Q) : ∀ w, M w ∈ Q := by
  classical
  have aux (T : Finset (Fin n)) :
      ∀ w : Fin n → W, (∀ i, i ∉ T → w i ∈ s) → M w ∈ Q := by
    induction T using Finset.induction_on with
    | empty =>
      intro w hw
      exact hq w (fun i => hw i (by simp))
    | @insert j T hj ih =>
      intro w hw
      let g := M.toLinearMap w j
      have hh : Submodule.span ℂ s ≤ Q.comap g := by
        apply Submodule.span_le.mpr
        intro x hx
        change M (Function.update w j x) ∈ Q
        apply ih
        intro i hi
        by_cases hij : i = j
        · subst i
          simpa using hx
        · rw [Function.update_of_ne hij]
          exact hw i (by simp [hij, hi])
      rw [hs] at hh
      have h : M (Function.update w j (w j)) ∈ Q :=
        hh (show w j ∈ (⊤ : Submodule ℂ W) from trivial)
      rwa [Function.update_eq_self] at h
  exact fun w => aux Finset.univ w (by simp)

theorem row_powers_span (a b : ℕ) (V : Type u) [AddCommGroup V] [Module ℂ V] :
    Submodule.span ℂ (Set.range (fun y : Fin a → V =>
      symMonomial a (SymPow b V) (fun i => symMonomial b V (fun _ => y i)))) = ⊤ := by
  classical
  let s : Set (SymPow b V) := Set.range (fun y : V => symMonomial b V (fun _ => y))
  have hs : Submodule.span ℂ s = ⊤ :=
    powers_force_top b V _ (fun y => Submodule.subset_span ⟨y, rfl⟩)
  refine monomials_force_top a (SymPow b V) _ ?_
  apply assembly_multilinear_mem (assembly_monomialML a (SymPow b V)) s hs _
  intro w hw
  change ∀ i, ∃ y : V, symMonomial b V (fun _ => y) = w i at hw
  choose y hy using hw
  apply Submodule.subset_span
  exact ⟨y, congrArg (symMonomial a (SymPow b V)) (funext hy)⟩

theorem canonical_maps_equal (a b : ℕ) (V : Type u) [AddCommGroup V] [Module ℂ V]
    (μ ν : SymPow b (SymPow a V) →ₗ[ℂ] SymPow a (SymPow b V))
    (hμ : IsCanonicalMap a b V μ) (hν : IsCanonicalMap a b V ν) : μ = ν := by
  classical
  let Q := LinearMap.ker (μ - ν)
  have heq : Q = ⊤ := by
    refine monomials_force_top b (SymPow a V) Q ?_
    let s := Set.range (symMonomial a V)
    have hs : Submodule.span ℂ s = ⊤ :=
      monomials_force_top a V _ (fun v => Submodule.subset_span ⟨v, rfl⟩)
    apply assembly_multilinear_mem (assembly_monomialML b (SymPow a V)) s hs Q
    intro w hw
    change ∀ j, ∃ v : Fin a → V, symMonomial a V v = w j at hw
    choose v hv using hw
    change (μ - ν) (symMonomial b (SymPow a V) w) = 0
    rw [← funext hv]
    exact sub_eq_zero.mpr ((hμ v).trans (hν v).symm)
  apply LinearMap.ext
  intro x
  have hx : x ∈ Q := by rw [heq]; trivial
  exact sub_eq_zero.mp (show μ x - ν x = 0 from hx)



end Problem
