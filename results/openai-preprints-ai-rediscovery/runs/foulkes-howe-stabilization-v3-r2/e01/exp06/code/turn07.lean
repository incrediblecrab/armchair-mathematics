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


private theorem assembly_permanent_lift (a : ℕ) (V : Type u) [AddCommGroup V] [Module ℂ V]
    {A : Type*} [CommRing A] [Algebra ℂ A] (g : Fin a → V →ₗ[ℂ] A) :
    ∃ l : SymPow a V →ₗ[ℂ] A, ∀ v : Fin a → V,
      l (symMonomial a V v) = ∑ σ : Equiv.Perm (Fin a), ∏ i, g i (v (σ i)) := by
  classical
  let r : (SymPow a V →ₗ[ℂ] A) →ₗ[ℂ] ((Fin a → V) → A) :=
    { toFun := fun l v => l (symMonomial a V v)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  let Q := LinearMap.range r
  let supp (f : Fin a → Fin a) := Finset.univ.image f
  let H (T : Finset (Fin a)) (v : Fin a → V) :=
    ∑ f : Fin a → Fin a, if supp f = T then ∏ j, g (f j) (v j) else 0
  have hsupp (f : Fin a → Fin a) (T : Finset (Fin a)) :
      supp f ⊆ T ↔ ∀ i, f i ∈ T := by simp [supp, Finset.image_subset_iff]
  have hc (T : Finset (Fin a)) : (∑ S ∈ T.powerset, H S) ∈ Q := by
    let m : V →ₗ[ℂ] A := ∑ i ∈ T, g i
    let F : SymmetricAlgebra ℂ V →ₐ[ℂ] A := SymmetricAlgebra.lift m
    refine ⟨F.toLinearMap.comp (symPowSubmodule a V).subtype, ?_⟩
    funext v
    change F (∏ j, SymmetricAlgebra.ι ℂ V (v j)) = _
    rw [map_prod, Finset.sum_apply]
    have hF (x : V) : F (SymmetricAlgebra.ι ℂ V x) = ∑ i ∈ T, g i x := by simp [F, m]
    simp_rw [hF]
    let z (j i : Fin a) := if i ∈ T then g i (v j) else 0
    have hz (j : Fin a) : ∑ i ∈ T, g i (v j) = ∑ i, z j i := by simp [z]
    simp_rw [hz]
    rw [Fintype.prod_sum z]
    change _ = ∑ S ∈ T.powerset, ∑ f : Fin a → Fin a,
      if supp f = S then ∏ j, g (f j) (v j) else 0
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro f _
    by_cases h : supp f ⊆ T
    · simp [Finset.mem_powerset, h, z, (hsupp f T).mp h]
    · obtain ⟨i, hi⟩ : ∃ i, f i ∉ T := by simpa [hsupp] using h
      have hzero : (∏ j, z j (f j)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (by simp [z, hi])
      simp [Finset.mem_powerset, h, hzero]
  have hH (T : Finset (Fin a)) : H T ∈ Q := by
    induction T using Finset.strongInductionOn with
    | _ T ih =>
      have hrest : (∑ S ∈ T.powerset.erase T, H S) ∈ Q := by
        apply Q.sum_mem
        intro S hS
        obtain ⟨hne, hsub⟩ := Finset.mem_erase.mp hS
        exact ih S (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.mem_powerset.mp hsub, hne⟩)
      have heq : H T = (∑ S ∈ T.powerset, H S) - ∑ S ∈ T.powerset.erase T, H S := by
        rw [← Finset.sum_erase_add _ H (show T ∈ T.powerset by simp)]
        abel
      exact heq.symm ▸ Q.sub_mem (hc T) hrest
  obtain ⟨l, hl⟩ := hH Finset.univ
  refine ⟨l, fun v => ?_⟩
  have hv := congrFun hl v
  change l (symMonomial a V v) = H Finset.univ v at hv
  rw [hv]
  let F := Finset.univ.filter (fun f : Fin a → Fin a => supp f = Finset.univ)
  have good (f : Fin a → Fin a) : f ∈ F ↔ Function.Bijective f := by
    rw [← Finite.surjective_iff_bijective]
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h j
      have hj : j ∈ supp f := h ▸ Finset.mem_univ j
      obtain ⟨i, _, he⟩ := Finset.mem_image.mp hj
      exact ⟨i, he⟩
    · intro h
      apply Finset.eq_univ_of_forall
      intro j
      obtain ⟨i, rfl⟩ := h j
      exact Finset.mem_image_of_mem f (Finset.mem_univ i)
  unfold H
  rw [← Finset.sum_filter]
  change (∑ f ∈ F, ∏ j, g (f j) (v j)) = _
  refine Finset.sum_bij' (fun f hf => (Equiv.ofBijective f ((good f).mp hf)).symm)
    (fun (σ : Equiv.Perm (Fin a)) _ => ⇑σ.symm) ?_ ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro σ _; exact (good _).mpr σ.symm.bijective
  · intro _ _; rfl
  · intro σ _
    change (Equiv.ofBijective (⇑σ.symm) σ.symm.bijective).symm = σ
    rw [show Equiv.ofBijective (⇑σ.symm) σ.symm.bijective = σ.symm from Equiv.ext (fun _ => rfl)]
    rfl
  · intro f hf
    let e := Equiv.ofBijective f ((good f).mp hf)
    change (∏ j, g (e j) (v j)) = ∏ i, g i (v (e.symm i))
    simpa only [Equiv.symm_apply_apply] using e.prod_comp (fun i => g i (v (e.symm i)))

theorem assembly_canonical_exists (a b : ℕ) (V : Type u) [AddCommGroup V] [Module ℂ V] :
    ∃ μ : SymPow b (SymPow a V) →ₗ[ℂ] SymPow a (SymPow b V), IsCanonicalMap a b V μ := by
  classical
  let A := SymmetricAlgebra ℂ V
  let T := PiTensorProduct ℂ (fun _ : Fin a => A)
  let ell : (Fin a → A) →* T :=
    { toFun := fun x => PiTensorProduct.tprod ℂ x
      map_one' := by first | rfl | solve | simp | exact?
      map_mul' := fun x y => (PiTensorProduct.tprod_mul_tprod x y).symm }
  let ins (i : Fin a) (x : V) : Fin a → A :=
    Function.update (1 : Fin a → A) i (SymmetricAlgebra.ι ℂ V x)
  let g (i : Fin a) : V →ₗ[ℂ] T :=
    ((PiTensorProduct.tprod ℂ (s := fun _ : Fin a => A)).toLinearMap
      (1 : Fin a → A) i).comp (SymmetricAlgebra.ι ℂ V)
  obtain ⟨l, hl⟩ := assembly_permanent_lift a V g
  let F : SymmetricAlgebra ℂ (SymPow a V) →ₐ[ℂ] T := SymmetricAlgebra.lift l
  have hF (x : SymPow a V) : F (SymmetricAlgebra.ι ℂ (SymPow a V) x) = l x := by simp [F]
  have he (v : Fin b → Fin a → V) :
      F (symMonomial b (SymPow a V) (fun j => symMonomial a V (v j))).val =
        ∑ σ : Fin b → Equiv.Perm (Fin a),
          PiTensorProduct.tprod ℂ (fun i => symMonomialRaw b V (fun j => v j ((σ j) i))) := by
    change F (∏ j, SymmetricAlgebra.ι ℂ (SymPow a V) (symMonomial a V (v j))) = _
    rw [map_prod]
    simp_rw [hF, hl]
    rw [Fintype.prod_sum (fun (j : Fin b) (σ : Equiv.Perm (Fin a)) => ∏ i, g i (v j (σ i)))]
    apply Finset.sum_congr rfl
    intro σ _
    change (∏ j, ∏ i, ell (ins i (v j ((σ j) i)))) =
      ell (fun i => symMonomialRaw b V (fun j => v j ((σ j) i)))
    calc
      _ = ∏ j, ell (∏ i, ins i (v j ((σ j) i))) := by
        apply Finset.prod_congr rfl
        intro j _
        exact (map_prod ell _ _).symm
      _ = ell (∏ j, ∏ i, ins i (v j ((σ j) i))) := (map_prod ell _ _).symm
      _ = _ := by
        apply congrArg ell
        funext i
        simp only [Finset.prod_apply, symMonomialRaw]
        apply Finset.prod_congr rfl
        intro j _
        calc
          _ = ins i (v j ((σ j) i)) i :=
            Finset.prod_eq_single i
              (fun k _ hki => by simp [ins, Function.update_of_ne (Ne.symm hki)]) (by simp)
          _ = _ := by simp [ins]
  obtain ⟨p, hp⟩ := (symPowSubmodule b V).subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (fun _ _ h => Subtype.ext h))
  have hproj (z : SymPow b V) : p z.val = z := DFunLike.congr_fun hp z
  let M : MultilinearMap ℂ (fun _ : Fin a => SymPow b V) (SymPow a (SymPow b V)) :=
    (((MultilinearMap.mkPiAlgebra ℂ (Fin a) (SymmetricAlgebra ℂ (SymPow b V))).compLinearMap
      (fun _ => SymmetricAlgebra.ι ℂ (SymPow b V)))).codRestrict (symPowSubmodule a (SymPow b V))
      (fun w => (symMonomial a (SymPow b V) w).property)
  let G : T →ₗ[ℂ] SymPow a (SymPow b V) := PiTensorProduct.lift (M.compLinearMap (fun _ => p))
  have hG (w : Fin a → Fin b → V) :
      G (PiTensorProduct.tprod ℂ (fun i => symMonomialRaw b V (w i))) =
        symMonomial a (SymPow b V) (fun i => symMonomial b V (w i)) := by
    calc
      _ = (M.compLinearMap (fun _ => p)) (fun i => symMonomialRaw b V (w i)) := by
        first | rfl | solve | simp [G] | exact?
      _ = _ := by
        change symMonomial a (SymPow b V) (fun i => p (symMonomial b V (w i)).val) = _
        simp_rw [hproj]
  let c : ℂ := ((a.factorial : ℂ)^b)⁻¹
  refine ⟨c • (G.comp (F.toLinearMap.comp (symPowSubmodule b (SymPow a V)).subtype)), ?_⟩
  intro v
  change c • G (F (symMonomial b (SymPow a V) (fun j => symMonomial a V (v j))).val) =
    c • ∑ σ : Fin b → Equiv.Perm (Fin a),
      symMonomial a (SymPow b V) (fun i => symMonomial b V (fun j => v j ((σ j) i)))
  rw [he, map_sum]
  apply congrArg (fun z : SymPow a (SymPow b V) => c • z)
  apply Finset.sum_congr rfl
  intro σ _
  exact hG (fun i j => v j ((σ j) i))



end Problem
