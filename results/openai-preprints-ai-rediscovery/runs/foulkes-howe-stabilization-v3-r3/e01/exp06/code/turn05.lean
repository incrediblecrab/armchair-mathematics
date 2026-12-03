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


theorem blueprint_exact_fiber_mem {ι κ E : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] [AddCommGroup E] [Module ℂ E]
    (S : Submodule ℂ E) (D : ι → Finset κ) (q : ι → E)
    (h : ∀ s : Finset κ, (∑ i : ι with D i ⊆ s, q i) ∈ S) :
    ∀ s : Finset κ, (∑ i : ι with D i = s, q i) ∈ S := by
  classical
  intro s
  induction s using Finset.strongInductionOn
  rename_i s ih
  let F (t : Finset κ) := ∑ i : ι with D i = t, q i
  have H : ∑ t ∈ s.powerset, F t = ∑ i : ι with D i ⊆ s, q i := by
    simp only [F, Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    simp [Finset.sum_ite_eq, Finset.mem_powerset]
  have hproper : ∑ t ∈ s.powerset.erase s, F t ∈ S := by
    apply Submodule.sum_mem
    intro t ht
    obtain ⟨hne, hsub⟩ := Finset.mem_erase.mp ht
    exact ih t (ssubset_of_subset_of_ne (Finset.mem_powerset.mp hsub) hne)
  have hfull : ∑ t ∈ s.powerset, F t ∈ S := by rw [H]; exact h s
  have he := Finset.sum_erase_add (s := s.powerset) F (by simp : s ∈ s.powerset)
  have hdiff := S.sub_mem hfull hproper
  rw [← he, add_sub_cancel_left] at hdiff
  exact hdiff

noncomputable def blueprint_monomialML (n : ℕ) (V : Type u) [AddCommGroup V] [Module ℂ V] :
    MultilinearMap ℂ (fun _ : Fin n => V) (SymPow n V) := by
  classical
  let F : MultilinearMap ℂ (fun _ : Fin n => V) (SymmetricAlgebra ℂ V) :=
    (MultilinearMap.mkPiAlgebra ℂ (Fin n) (SymmetricAlgebra ℂ V)).compLinearMap
      (fun _ => SymmetricAlgebra.ι ℂ V)
  exact {
    toFun := symMonomial n V
    map_update_add' := by intros; apply Subtype.ext; apply F.map_update_add
    map_update_smul' := by intros; apply Subtype.ext; apply F.map_update_smul
  }

theorem blueprint_polarization (n : ℕ) (V : Type u) [AddCommGroup V] [Module ℂ V]
    (S : Submodule ℂ (SymPow n V))
    (h : ∀ x : V, symMonomial n V (fun _ => x) ∈ S)
    (v : Fin n → V) : symMonomial n V v ∈ S := by
  classical
  let D (f : Fin n → Fin n) : Finset (Fin n) := Finset.univ.image f
  let q (f : Fin n → Fin n) := symMonomial n V (v ∘ f)
  let M := blueprint_monomialML n V
  have hsub (s : Finset (Fin n)) : (∑ f : Fin n → Fin n with D f ⊆ s, q f) ∈ S := by
    have heq : (∑ f : Fin n → Fin n with D f ⊆ s, q f) =
        M (fun _ => ∑ j : Fin n, if j ∈ s then v j else 0) := by
      rw [M.map_sum (fun (_ : Fin n) (j : Fin n) => if j ∈ s then v j else 0),
        Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro f _
      by_cases hf : D f ⊆ s
      · have hfs (i : Fin n) : f i ∈ s :=
          hf (Finset.mem_image_of_mem f (Finset.mem_univ i))
        simp only [if_pos hf, hfs, if_true]
        rfl
      · have hbad : ∃ i, f i ∉ s := by
          by_contra! hgood
          apply hf
          intro j hj
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hj
          exact hgood i
        obtain ⟨i, hi⟩ := hbad
        rw [if_neg hf]
        symm
        apply Subtype.ext
        change (∏ k : Fin n, SymmetricAlgebra.ι ℂ V (if f k ∈ s then v (f k) else 0)) = 0
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
    rw [heq]
    exact h _
  let U := Finset.univ.filter (fun f : Fin n → Fin n => D f = Finset.univ)
  have hU : (∑ f ∈ U, q f) ∈ S := blueprint_exact_fiber_mem S D q hsub Finset.univ
  have he (f : Fin n → Fin n) (hf : f ∈ U) : q f = symMonomial n V v := by
    have hf' : D f = Finset.univ := (Finset.mem_filter.mp hf).2
    have surj : Function.Surjective f := by
      intro i
      have hi : i ∈ D f := by rw [hf']; exact Finset.mem_univ _
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hi
      exact ⟨j, hj⟩
    let e := Equiv.ofBijective f (Finite.surjective_iff_bijective.mp surj)
    apply Subtype.ext
    exact e.prod_comp (fun i => SymmetricAlgebra.ι ℂ V (v i))
  have hid : (id : Fin n → Fin n) ∈ U := by simp [U, D]
  have hpos : 0 < U.card := Finset.card_pos.mpr ⟨_, hid⟩
  have hn : (U.card : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hpos)
  rw [Finset.sum_congr rfl he, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ] at hU
  simpa [smul_smul, hn] using S.smul_mem ((U.card : ℂ)⁻¹) hU



end Problem
