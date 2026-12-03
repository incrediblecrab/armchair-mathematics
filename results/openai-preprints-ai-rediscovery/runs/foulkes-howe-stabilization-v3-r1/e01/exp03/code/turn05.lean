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
      (Fintype.card A ^ Fintype.card U) • ∑ τ, T τ := by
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
    cases j <;> simp [v]
  unfold canonicalFormula at hcan
  simp_rw [heq] at hcan
  rw [pad_restr_sum] at hcan
  have h1 := pad_cancel _ (by positivity : ((a.factorial : ℂ) ^ b)⁻¹ ≠ 0) hcan
  have hn : ((Fintype.card A ^ Fintype.card U : ℕ) : ℂ) ≠ 0 := by
    dsimp [A]
    simp [Fintype.card_perm, Nat.factorial_ne_zero]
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
  simp [Finset.card_erase_of_mem, ← pow_mul, mul_comm]

private theorem pad_target_prod {b : ℕ} (J N : Finset (Fin b)) (hd : Disjoint J N)
    {M : Type*} [CommMonoid M] (v : Fin b → M) (w : M)
    (g : {j : Fin b // j ∉ J ∪ N} → M) (hw : ∀ j ∈ N, v j = w)
    (hg : ∀ t, v t.val = g t) :
    ∏ j, v j = ((∏ j : ↥J, v j) * w ^ N.card) * ∏ t, g t := by
  classical
  let E := Equiv.sumCompl (fun j : Fin b => j ∈ J ∪ N)
  rw [← E.prod_comp v, Fintype.prod_sum_type]
  change (∏ j : ↥(J ∪ N), v j) * (∏ t : {j : Fin b // j ∉ J ∪ N}, v t.val) = _
  rw [← Finset.prod_subtype (J ∪ N) (fun _ => Iff.rfl) v, Finset.prod_union hd,
    Finset.prod_subtype J (fun _ => Iff.rfl) v]
  have hn : ∏ j ∈ N, v j = w ^ N.card := by
    calc
      _ = ∏ _j ∈ N, w := Finset.prod_congr rfl hw
      _ = _ := by simp
  simp_rw [hn, hg]

private theorem pad_layout {a b : ℕ} (V : Type u) [AddCommGroup V] [Module ℂ V]
    (ha : 2 ≤ a) (x : Fin a → Fin b → V) (J S : Finset (Fin b)) (w : V)
    (hJS : Disjoint J S) (hcard : (a - 1) * J.card ≤ S.card)
    (hc : ∀ j : Fin b, j ∉ J → ∀ i i' : Fin a, x i j = x i' j)
    (hw : ∀ j ∈ S, ∀ i : Fin a, x i j = w) :
    ∃ (d : ℕ) (K : Finset (Fin b)) (e : Fin d ⊕ {j : Fin b // j ∉ K} ≃ Fin b)
      (z : Option (Fin d) → V) (g : {j : Fin b // j ∉ K} → V) (r : Fin d → Fin a),
      ∀ s : Equiv.Perm (Fin a),
        padOut e z g (fun i h => if i = s (r h) then some h else none) =
          symMonomial a (SymPow b V) (fun i => symMonomial b V (x i)) := by
  classical
  obtain ⟨N, hNS, hN⟩ := Finset.exists_subset_card_eq hcard
  have hd := Finset.disjoint_of_subset_right hNS hJS
  let d := a * J.card
  let L : Fin d ≃ Fin a × ↥J := Fintype.equivOfCardEq (by simp [d])
  have hK : (J ∪ N).card = d := by
    rw [Finset.card_union_of_disjoint hd, hN]
    have h : 1 + (a - 1) = a := by omega
    dsimp [d]
    rw [← h] at ⊢
    simp only [h, Nat.add_mul, Nat.one_mul]
  let Q : Fin d ≃ ↥(J ∪ N) := Fintype.equivOfCardEq (by simp [hK])
  let e := (Equiv.sumCongr Q (Equiv.refl {j : Fin b // j ∉ J ∪ N})).trans
    (Equiv.sumCompl (fun j : Fin b => j ∈ J ∪ N))
  let z : Option (Fin d) → V := fun o => o.elim w (fun h => x (L h).1 (L h).2)
  let k₀ : Fin a := ⟨0, by omega⟩
  let g : {j : Fin b // j ∉ J ∪ N} → V := fun j => x k₀ j
  refine ⟨d, J ∪ N, e, z, g, fun h => (L h).1, ?_⟩
  intro s
  let A := SymmetricAlgebra.ι ℂ V
  have hr (k : Fin a) :
      padRow e z g (fun h => if s k = s (L h).1 then some h else none) =
        symMonomial b V (x k) := by
    apply Subtype.ext
    rw [padRow_prod]
    change (∏ h, A (z (if s k = s (L h).1 then some h else none))) * (∏ t, A (g t)) =
      ∏ j, A (x k j)
    have hprod :
        (∏ h, A (z (if s k = s (L h).1 then some h else none))) =
          (∏ j : ↥J, A (x k j)) * (A w) ^ ((a-1) * J.card) := by
      rw [← pad_active_prod J L (fun i j => A (x i j)) (A w) k]
      apply Finset.prod_congr rfl
      intro h _
      by_cases he : k = (L h).1 <;> simp [s.injective.eq_iff, he, z]
    rw [hprod, ← hN]
    symm
    apply pad_target_prod J N hd (fun j => A (x k j)) (A w) (fun t => A (g t))
    · intro j hj
      rw [hw j (hNS hj) k]
    · intro t
      exact congrArg A (hc t (fun h => t.property (Finset.mem_union_left _ h)) k k₀)
  apply Subtype.ext
  change (∏ i, SymmetricAlgebra.ι ℂ (SymPow b V)
    (padRow e z g (fun h => if i = s (L h).1 then some h else none))) =
    ∏ i, SymmetricAlgebra.ι ℂ (SymPow b V) (symMonomial b V (x i))
  symm
  exact Fintype.prod_equiv s _ _ (fun k => congrArg (SymmetricAlgebra.ι ℂ _) (hr k).symm)



end Problem
