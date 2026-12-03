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
      by_cases hk : k = i <;> by_cases hl : l = j <;> simp [padExp, hk, hl]
  simp only [padIndex, Finsupp.finsetSum_apply, he, Finset.sum_ite_irrel, Finset.sum_const_zero]
  simp [padCount]

private theorem padCount_total {d : ℕ} (t : Fin d → Option (Fin d)) :
    ∑ o, padCount t o = d := by
  classical
  simpa [padCount] using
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
  exact (MvPolynomial.basisMonomials (Fin a × Fin d) ℂ).constr ℂ
    (fun p => if h : ∃ f, padIndex f = p then F h.choose else 0)

private theorem padWordMap_spec {a d : ℕ} {M : Type*} [AddCommGroup M] [Module ℂ M]
    (F : (Fin a → Fin d → Option (Fin d)) → M)
    (hF : ∀ f g, padIndex f = padIndex g → F f = F g)
    (f : Fin a → Fin d → Option (Fin d)) :
    padWordMap F (MvPolynomial.monomial (padIndex f) 1) = F f := by
  classical
  have h : ∃ g, padIndex g = padIndex f := ⟨f, rfl⟩
  have hb : MvPolynomial.basisMonomials (Fin a × Fin d) ℂ (padIndex f) =
      MvPolynomial.monomial (padIndex f) 1 := rfl
  unfold padWordMap
  rw [← hb, Module.Basis.constr_basis, dif_pos h]
  exact hF _ _ h.choose_spec

private noncomputable def padVar {a d : ℕ} (i : Fin a) (o : Option (Fin d)) :
    MvPolynomial (Fin a × Fin d) ℂ :=
  match o with
  | none => 1
  | some j => MvPolynomial.X (i,j)

private theorem padMono_prod {α β : Type*} (s : Finset α) (t : α → β →₀ ℕ) :
    (∏ i ∈ s, (MvPolynomial.monomial (t i) 1 : MvPolynomial β ℂ)) =
      MvPolynomial.monomial (∑ i ∈ s, t i) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => simp [hx, ih, MvPolynomial.monomial_mul]

private theorem padWord_poly {a d : ℕ} (f : Fin a → Fin d → Option (Fin d)) :
    (∏ h, ∏ i, padVar i (f i h)) = MvPolynomial.monomial (padIndex f) 1 := by
  classical
  have hv (i : Fin a) (o : Option (Fin d)) :
      padVar i o = MvPolynomial.monomial (padExp i o) 1 := by
    cases o <;> simp [padVar, padExp, MvPolynomial.X]
  rw [Finset.prod_comm]
  simp_rw [hv, padMono_prod]
  rfl

private noncomputable def padCol {a d : ℕ} (c : Fin a → Option (Fin d)) :
    MvPolynomial (Fin a × Fin d) ℂ :=
  ∑ σ : Equiv.Perm (Fin a), ∏ i, padVar (σ i) (c i)

private theorem padCol_poly {a d : ℕ} (C : Fin d → Fin a → Option (Fin d)) :
    ∏ h, padCol (C h) = ∑ τ : Fin d → Equiv.Perm (Fin a),
      MvPolynomial.monomial (padIndex (fun i h => C h ((τ h) i))) 1 := by
  classical
  have hc (c : Fin a → Option (Fin d)) :
      padCol c = ∑ σ : Equiv.Perm (Fin a), ∏ i, padVar i (c (σ i)) := by
    let E : Equiv.Perm (Fin a) ≃ Equiv.Perm (Fin a) :=
      ⟨fun s => s.symm, fun s => s.symm, fun _ => rfl, fun _ => rfl⟩
    apply Fintype.sum_equiv E
    intro s
    apply Fintype.prod_equiv s
    intro i
    simp [E]
  simp_rw [hc]
  rw [Fintype.prod_sum]
  exact Finset.sum_congr rfl (fun τ _ => padWord_poly (fun i h => C h ((τ h) i)))

private theorem padOrbit_poly {a d : ℕ} (r : Fin d → Fin a) (s : Equiv.Perm (Fin a)) :
    (∏ h, (MvPolynomial.X (s (r h),h) : MvPolynomial (Fin a × Fin d) ℂ)) =
      MvPolynomial.monomial
        (padIndex (fun i h => if i = s (r h) then some h else none)) 1 := by
  classical
  rw [← padWord_poly]
  apply Finset.prod_congr rfl
  intro h _
  have hr (i : Fin a) :
      padVar i (if i = s (r h) then some h else none) =
        if i = s (r h) then (MvPolynomial.X (s (r h), h) : MvPolynomial (Fin a × Fin d) ℂ)
        else 1 := by
    by_cases hi : i = s (r h) <;> simp [hi, padVar]
  simp [hr]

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

private theorem padOut_congr {a b d : ℕ} {U : Type*} [Fintype U] {V : Type u}
    [AddCommGroup V] [Module ℂ V] (e : Fin d ⊕ U ≃ Fin b)
    (z : Option (Fin d) → V) (g : U → V) (f f' : Fin a → Fin d → Option (Fin d))
    (hf : padIndex f = padIndex f') : padOut e z g f = padOut e z g f' := by
  apply congrArg (symMonomial a (SymPow b V))
  funext i
  apply Subtype.ext
  rw [padRow_prod, padRow_prod, padProd_eq hf i (fun o => SymmetricAlgebra.ι ℂ V (z o))]

private theorem pad_cancel {M : Type*} [AddCommGroup M] [Module ℂ M]
    (H : Submodule ℂ M) {c : ℂ} (hc : c ≠ 0) {y : M} (h : c • y ∈ H) : y ∈ H := by
  simpa [smul_smul, hc] using H.smul_mem c⁻¹ h

private theorem pad_cancel_nat {M : Type*} [AddCommGroup M] [Module ℂ M]
    (H : Submodule ℂ M) (n : ℕ) (hn : n ≠ 0) {y : M} (h : n • y ∈ H) : y ∈ H := by
  apply pad_cancel H (show (n : ℂ) ≠ 0 by exact_mod_cast hn)
  simpa only [Nat.cast_smul_eq_nsmul] using h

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
  have hf : (a.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero a
  exact pad_cancel_nat _ _ (pow_ne_zero _ (Fintype.card_pos (α := Equiv.Perm (Fin a))).ne')
    (pad_cancel _ (inv_ne_zero (pow_ne_zero b hf)) hcan)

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
  have ht (B : Finset (Fin b)) : (∏ j ∈ B, v j) = ∏ j : ↥B, v j :=
    Finset.prod_subtype B (fun _ => Iff.rfl) v
  rw [← ht (J ∪ N), Finset.prod_union hd, ht J]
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
    simpa only [Nat.add_mul, Nat.one_mul] using congrArg (fun t : ℕ => t * J.card) h
  let Q : Fin d ≃ ↥(J ∪ N) := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin, Fintype.card_coe, hK])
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

theorem padded_mem_range_of_orbit_span
    (horbit : ∀ (a d : ℕ) (r : Fin d → Fin a),
      let R := MvPolynomial (Fin a × Fin d) ℂ
      let col : (Fin a → Option (Fin d)) → R := fun c =>
        ∑ σ : Equiv.Perm (Fin a), ∏ i : Fin a,
          match c i with
          | none => (1 : R)
          | some j => MvPolynomial.X (σ i, j)
      (∑ σ : Equiv.Perm (Fin a), ∏ j : Fin d, (MvPolynomial.X (σ (r j), j) : R)) ∈
        Submodule.span ℂ (Set.range (fun C : Fin d → Fin a → Option (Fin d) =>
          ∏ h : Fin d, col (C h))))
    (a b : ℕ) (V : Type u) [AddCommGroup V] [Module ℂ V]
    (ha : 2 ≤ a) (μ : SymPow b (SymPow a V) →ₗ[ℂ] SymPow a (SymPow b V))
    (hμ : IsCanonicalMap a b V μ) (x : Fin a → Fin b → V)
    (J S : Finset (Fin b)) (w : V) (hJS : Disjoint J S)
    (hcard : (a - 1) * J.card ≤ S.card)
    (hc : ∀ j : Fin b, j ∉ J → ∀ i i' : Fin a, x i j = x i' j)
    (hw : ∀ j ∈ S, ∀ i : Fin a, x i j = w) :
    symMonomial a (SymPow b V) (fun i => symMonomial b V (x i)) ∈ LinearMap.range μ := by
  classical
  obtain ⟨d, K, e, z, g, r, hl⟩ := pad_layout V ha x J S w hJS hcard hc hw
  let F : (Fin a → Fin d → Option (Fin d)) → SymPow a (SymPow b V) := padOut e z g
  let Φ := padWordMap F
  have hF : ∀ f f', padIndex f = padIndex f' → F f = F f' := padOut_congr e z g
  have hle : Submodule.span ℂ (Set.range (fun C : Fin d → Fin a → Option (Fin d) =>
      ∏ h, padCol (C h))) ≤ (LinearMap.range μ).comap Φ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨C, rfl⟩
    change padWordMap F (∏ h, padCol (C h)) ∈ LinearMap.range μ
    rw [padCol_poly, map_sum]
    simp_rw [padWordMap_spec F hF]
    exact pad_columns_range e z g μ hμ C
  have ho : padWordMap F (∑ s : Equiv.Perm (Fin a), ∏ j : Fin d,
      (MvPolynomial.X (s (r j),j) : MvPolynomial (Fin a × Fin d) ℂ)) ∈ LinearMap.range μ :=
    hle (horbit a d r)
  rw [map_sum] at ho
  simp_rw [padOrbit_poly r, padWordMap_spec F hF] at ho
  dsimp only [F] at ho
  simp_rw [hl] at ho
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at ho
  exact pad_cancel_nat _ _ (Nat.factorial_ne_zero a) ho



end Problem
