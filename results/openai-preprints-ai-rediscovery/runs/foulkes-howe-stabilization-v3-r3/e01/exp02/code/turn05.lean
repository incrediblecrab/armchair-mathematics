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


noncomputable def smMulti (n : ℕ) (V : Type u) [AddCommGroup V] [Module ℂ V] :
    MultilinearMap ℂ (fun _ : Fin n => V) (SymPow n V) :=
  (((MultilinearMap.mkPiAlgebra ℂ (Fin n) (SymmetricAlgebra ℂ V)).compLinearMap
    (fun _ => SymmetricAlgebra.ι ℂ V)).codRestrict (symPowSubmodule n V)
      (fun v => (symMonomial n V v).property))

theorem smMulti_apply (n : ℕ) (V : Type u) [AddCommGroup V] [Module ℂ V] (v : Fin n → V) :
    smMulti n V v = symMonomial n V v := rfl

theorem sm_const_range (a b : ℕ) (V : Type u) [AddCommGroup V] [Module ℂ V]
    (μ : SymPow b (SymPow a V) →ₗ[ℂ] SymPow a (SymPow b V))
    (hμ : IsCanonicalMap a b V μ) (v : Fin b → V) :
    symMonomial a (SymPow b V) (fun _ => symMonomial b V v) ∈ μ.range := by
  classical
  refine ⟨_, (hμ (fun j _ => v j)).trans ?_⟩
  simp only [canonicalFormula, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_perm, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ, Nat.cast_pow, smul_smul]
  simp [Nat.factorial_ne_zero]

noncomputable def smTensorMon {ι : Type*} (A : Type u) [CommSemiring A] [Algebra ℂ A] :
    (ι → A) →* PiTensorProduct ℂ (fun _ : ι => A) where
  toFun := PiTensorProduct.tprod ℂ
  map_one' := PiTensorProduct.one_def.symm
  map_mul' x y := (PiTensorProduct.tprod_mul_tprod x y).symm

theorem smTensorSlots {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Type u} [CommSemiring A] [Algebra ℂ A] (x : ι → A) :
    (∏ i, PiTensorProduct.singleAlgHom (R := ℂ) (A := fun _ : ι => A) i (x i)) =
      PiTensorProduct.tprod ℂ x := by
  classical
  change (∏ i, smTensorMon A (Pi.mulSingle i (x i))) = smTensorMon A x
  rw [← map_prod]
  congr 1
  funext i
  simp [Finset.prod_apply, Finset.prod_pi_mulSingle]

theorem sm_diag_range (a b : ℕ)
    (h :
      let L (i : Fin a) (w : Fin a → ℂ) : MvPolynomial (Fin a × Fin a) ℂ :=
        ∑ t : Fin a, MvPolynomial.C (w t) * MvPolynomial.X (i, t)
      let N (w : Fin a → ℂ) := ∏ i : Fin a, L i w
      (∑ σ : Equiv.Perm (Fin a), ∏ i : Fin a,
          (MvPolynomial.X (i, σ i) : MvPolynomial (Fin a × Fin a) ℂ) ^ b) ∈
        Submodule.span ℂ (Set.range (fun w : Fin b → Fin a → ℂ =>
          ∏ j : Fin b, N (w j))))
    (V : Type u) [AddCommGroup V] [Module ℂ V]
    (μ : SymPow b (SymPow a V) →ₗ[ℂ] SymPow a (SymPow b V))
    (hμ : IsCanonicalMap a b V μ) (v : Fin a → V) :
    symMonomial a (SymPow b V) (fun i => symMonomial b V (fun _ => v i)) ∈ μ.range := by
  classical
  let A := SymmetricAlgebra ℂ V
  let inc (i : Fin a) := PiTensorProduct.singleAlgHom (R := ℂ) (A := fun _ : Fin a => A) i
  let ev := MvPolynomial.aeval (R := ℂ) (fun p : Fin a × Fin a =>
    inc p.1 (SymmetricAlgebra.ι ℂ V (v p.2)))
  obtain ⟨q,hq⟩ := (symPowSubmodule b V).exists_isCompl
  let pr := (symPowSubmodule b V).projectionOnto q hq
  let fold := PiTensorProduct.lift ((smMulti a (SymPow b V)).compLinearMap (fun _ => pr))
  let F := fold.comp ev.toLinearMap
  have hp (z : Fin a → Fin b → V) :
      fold (∏ i, inc i (symMonomialRaw b V (z i))) =
        symMonomial a (SymPow b V) (fun i => symMonomial b V (z i)) := by
    rw [show (∏ i, inc i (symMonomialRaw b V (z i))) = _ from smTensorSlots _]
    simp only [fold, PiTensorProduct.lift.tprod, MultilinearMap.compLinearMap_apply,
      smMulti_apply]
    congr 1
    funext i
    exact Submodule.projectionOnto_apply_left hq (symMonomial b V (z i))
  let L (i : Fin a) (w : Fin a → ℂ) : MvPolynomial (Fin a × Fin a) ℂ :=
    ∑ t, MvPolynomial.C (w t) * MvPolynomial.X (i,t)
  have hg (w : Fin b → Fin a → ℂ) :
      F (∏ j, ∏ i, L i (w j)) ∈ μ.range := by
    let y (j : Fin b) := ∑ t, w j t • v t
    have hl (j : Fin b) (i : Fin a) :
        ev (L i (w j)) = inc i (SymmetricAlgebra.ι ℂ V (y j)) := by
      simp [L, ev, y, Algebra.smul_def, map_sum]
      apply Finset.sum_congr rfl
      intro t _
      exact congrArg (fun c => c * _) ((inc i).commutes (w j t)).symm
    change fold (ev _) ∈ _
    simp only [map_prod, hl]
    rw [Finset.prod_comm]
    simp only [← map_prod]
    change fold (∏ i, inc i (symMonomialRaw b V y)) ∈ _
    rw [hp (fun _ => y)]
    exact sm_const_range a b V μ hμ y
  have hle : Submodule.span ℂ (Set.range (fun w : Fin b → Fin a → ℂ =>
      ∏ j, ∏ i, L i (w j))) ≤ μ.range.comap F := by
    apply Submodule.span_le.mpr
    rintro _ ⟨w,rfl⟩
    exact hg w
  have hs := hle h
  change F _ ∈ μ.range at hs
  have hd (σ : Equiv.Perm (Fin a)) :
      F (∏ i, (MvPolynomial.X (i, σ i)) ^ b) =
        symMonomial a (SymPow b V) (fun i => symMonomial b V (fun _ => v i)) := by
    change fold (ev _) = _
    rw [map_prod]
    simp only [ev, map_pow, MvPolynomial.aeval_X]
    simp only [← map_pow]
    have e := hp (fun i _ => v (σ i))
    simp only [symMonomialRaw, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at e
    rw [e]
    apply Subtype.ext
    exact Equiv.prod_comp σ (fun i => SymmetricAlgebra.ι ℂ (SymPow b V) (symMonomial b V (fun _ => v i)))
  rw [map_sum] at hs
  simp only [hd, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℂ] at hs
  simpa [smul_smul, Nat.factorial_ne_zero] using μ.range.smul_mem (a.factorial : ℂ)⁻¹ hs

theorem sm_cover_sum {ι A : Type*} [Fintype ι] [CommRing A] [Algebra ℂ A]
    (p : Submodule ℂ A) (v : ι → A)
    (h : ∀ s : Finset ι, (∑ i ∈ s, v i) ^ Fintype.card ι ∈ p) :
    (∏ i, v i) ∈ p := by
  classical
  let I (f : ι → ι) := Finset.univ.image f
  let W (f : ι → ι) := ∏ j, v (f j)
  let C (s : Finset ι) := ∑ f ∈ Finset.univ.filter (fun f => I f = s), W f
  have ht (s : Finset ι) : ∑ t ∈ s.powerset, C t ∈ p := by
    have es : Fintype.piFinset (fun _ : ι => s) =
        Finset.univ.filter (fun f => I f ⊆ s) := by
      ext f
      simp [Fintype.mem_piFinset, I, Finset.image_subset_iff]
    have e := Finset.prod_univ_sum (fun _ : ι => s) (fun _ i => v i)
    simp only [Finset.prod_const, Finset.card_univ, es] at e
    have hh := h s
    rw [e] at hh
    simp only [C, Finset.sum_filter]
    rw [Finset.sum_comm]
    simpa [Finset.sum_filter, W] using hh
  have hc (s : Finset ι) : C s ∈ p := by
    induction s using Finset.strongInductionOn
    rename_i s ih
    have he := Finset.sum_erase_add s.powerset C
      (Finset.mem_powerset.mpr (Finset.Subset.rfl : s ⊆ s))
    have hh : ∑ t ∈ s.powerset.erase s, C t ∈ p := by
      apply p.sum_mem
      intro t ht
      exact ih t (ssubset_of_subset_of_ne
        (Finset.mem_powerset.mp (Finset.mem_erase.mp ht).2) (Finset.mem_erase.mp ht).1)
    have hd := p.sub_mem (ht s) hh
    rwa [← he, add_sub_cancel_left] at hd
  let U := Finset.univ.filter (fun f => I f = Finset.univ)
  have hu : U.Nonempty := ⟨id, by simp [U, I]⟩
  have ew (f : ι → ι) (hf : f ∈ U) : W f = ∏ i, v i := by
    have hs : Function.Surjective f := by
      intro i
      have he := (Finset.mem_filter.mp hf).2
      have hi : i ∈ I f := he ▸ Finset.mem_univ i
      obtain ⟨x, _, hx⟩ := Finset.mem_image.mp hi
      exact ⟨x, hx⟩
    exact (Equiv.ofBijective f ⟨(Finite.injective_iff_surjective).mpr hs, hs⟩).prod_comp v
  have he : C Finset.univ = (U.card : ℂ) • (∏ i, v i) := by
    change ∑ f ∈ U, W f = _
    rw [Finset.sum_congr rfl ew]
    simp [Nat.cast_smul_eq_nsmul]
  have hh := hc Finset.univ
  rw [he] at hh
  have hne : (U.card : ℂ) ≠ 0 := by exact_mod_cast hu.card_pos.ne'
  simpa [smul_smul, hne] using p.smul_mem (U.card : ℂ)⁻¹ hh

theorem sm_span (n : ℕ) (V : Type u) [AddCommGroup V] [Module ℂ V] :
    Submodule.span ℂ (Set.range (symMonomial n V)) = ⊤ := by
  apply Submodule.map_injective_of_injective (symPowSubmodule n V).subtype_injective
  rw [Submodule.map_span, Submodule.map_subtype_top, ← Set.range_comp]
  rfl

theorem sm_pure_span (n : ℕ) (V : Type u) [AddCommGroup V] [Module ℂ V] :
    Submodule.span ℂ (Set.range (fun z : V => symMonomial n V (fun _ => z))) = ⊤ := by
  classical
  let p := Submodule.span ℂ (Set.range (fun z : V => symMonomial n V (fun _ => z)))
  change p = ⊤
  apply top_unique
  rw [← sm_span n V]
  apply Submodule.span_le.mpr
  rintro _ ⟨x,rfl⟩
  let f := (symPowSubmodule n V).subtype
  have hh : symMonomialRaw n V x ∈ p.map f := by
    apply sm_cover_sum (p.map f) (fun i => SymmetricAlgebra.ι ℂ V (x i))
    intro s
    let y := ∑ i ∈ s, x i
    refine ⟨symMonomial n V (fun _ => y), Submodule.subset_span (Set.mem_range_self y), ?_⟩
    change (∏ _ : Fin n, SymmetricAlgebra.ι ℂ V y) = _
    simp [y, map_sum]
  obtain ⟨z,hz,he⟩ := hh
  have eq : z = symMonomial n V x := (symPowSubmodule n V).subtype_injective he
  exact eq ▸ hz

theorem surjective_of_diagonal_span (a b : ℕ)
    (h :
      let L (i : Fin a) (w : Fin a → ℂ) : MvPolynomial (Fin a × Fin a) ℂ :=
        ∑ t : Fin a, MvPolynomial.C (w t) * MvPolynomial.X (i, t)
      let N (w : Fin a → ℂ) := ∏ i : Fin a, L i w
      (∑ σ : Equiv.Perm (Fin a), ∏ i : Fin a,
          (MvPolynomial.X (i, σ i) : MvPolynomial (Fin a × Fin a) ℂ) ^ b) ∈
        Submodule.span ℂ (Set.range (fun w : Fin b → Fin a → ℂ =>
          ∏ j : Fin b, N (w j))))
    (V : Type u) [AddCommGroup V] [Module ℂ V]
    (μ : SymPow b (SymPow a V) →ₗ[ℂ] SymPow a (SymPow b V))
    (hμ : IsCanonicalMap a b V μ) : Function.Surjective μ := by
  classical
  apply LinearMap.range_eq_top.mp
  apply top_unique
  rw [← sm_span a (SymPow b V)]
  apply Submodule.span_le.mpr
  rintro _ ⟨v,rfl⟩
  let Q := μ.range.mkQ
  have e : Q.compMultilinearMap (smMulti a (SymPow b V)) = 0 := by
    apply MultilinearMap.ext_of_span_eq_top
      (g := fun ⦃_ : Fin a⦄ (z : V) => symMonomial b V (fun _ => z))
      (fun _ => sm_pure_span b V)
    intro w
    change μ.range.mkQ _ = 0
    exact (Submodule.Quotient.mk_eq_zero μ.range).mpr (sm_diag_range a b h V μ hμ w)
  apply (Submodule.Quotient.mk_eq_zero μ.range).mp
  change (Q.compMultilinearMap (smMulti a (SymPow b V))) v = 0
  rw [e]
  rfl



end Problem
