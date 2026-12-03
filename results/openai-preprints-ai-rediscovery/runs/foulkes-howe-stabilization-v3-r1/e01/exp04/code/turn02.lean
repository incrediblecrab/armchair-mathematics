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


private noncomputable def padSlot (n : ℕ) (E : Type*) [AddCommGroup E] [Module ℂ E]
    (v : Fin n → E) (i : Fin n) : E →ₗ[ℂ] SymPow n E := by
  classical
  let c := ∏ j ∈ (Finset.univ : Finset (Fin n)).erase i, SymmetricAlgebra.ι ℂ E (v j)
  have he (y : E) :
      (symMonomial n E (Function.update v i y)).val = SymmetricAlgebra.ι ℂ E y * c := by
    change (∏ j, SymmetricAlgebra.ι ℂ E (Function.update v i y j)) = _
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self]
    congr 1
    apply Finset.prod_congr rfl
    intro j hj
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  exact {
    toFun := fun y => symMonomial n E (Function.update v i y)
    map_add' := by intro x y; apply Subtype.ext; simp [he, add_mul]
    map_smul' := by intro r x; apply Subtype.ext; simp [he]
  }

@[simp] private theorem padSlot_apply (n : ℕ) (E : Type*) [AddCommGroup E] [Module ℂ E]
    (v : Fin n → E) (i : Fin n) (y : E) :
    padSlot n E v i y = symMonomial n E (Function.update v i y) := rfl

private theorem pad_one_replacement {E F : Type*} [AddCommGroup E] [Module ℂ E]
    [AddCommGroup F] [Module ℂ F] (U : Submodule ℂ F) (L : E →ₗ[ℂ] F)
    (s : Set E) {v : E} (hv : v ∈ Submodule.span ℂ s) (hbad : L v ∉ U) :
    ∃ w ∈ s, L w ∉ U := by
  by_contra! h
  have hle : Submodule.span ℂ s ≤ U.comap L :=
    Submodule.span_le.mpr (fun w hw => h w hw)
  exact hbad (hle hv)

private theorem padMon_span (n : ℕ) (E : Type*) [AddCommGroup E] [Module ℂ E] :
    Submodule.span ℂ (Set.range (symMonomial n E)) = ⊤ := by
  let S := Submodule.span ℂ (Set.range (symMonomial n E))
  have h : symPowSubmodule n E ≤ S.map (symPowSubmodule n E).subtype := by
    apply Submodule.span_le.mpr
    rintro z ⟨v, rfl⟩
    exact ⟨symMonomial n E v, Submodule.subset_span (Set.mem_range_self v), rfl⟩
  apply top_unique
  intro x _
  obtain ⟨y, hy, he⟩ := h x.property
  exact (Subtype.ext he : y = x) ▸ hy

private noncomputable def padArray {a b : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    (x : Fin a → Fin b → V) : SymPow a (SymPow b V) :=
  symMonomial a (SymPow b V) (fun i => symMonomial b V (x i))

private theorem pad_bad_array {a b : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    (U : Submodule ℂ (SymPow a (SymPow b V))) (hn : U ≠ ⊤) :
    ∃ x : Fin a → Fin b → V, padArray x ∉ U := by
  classical
  have hout : ∃ v : Fin a → SymPow b V, symMonomial a (SymPow b V) v ∉ U := by
    by_contra! h
    apply hn
    apply top_unique
    rw [← padMon_span a (SymPow b V)]
    apply Submodule.span_le.mpr
    rintro _ ⟨v, rfl⟩
    exact h v
  obtain ⟨v, hv⟩ := hout
  have aux (s : Finset (Fin a)) : ∃ z : Fin a → SymPow b V,
      symMonomial a (SymPow b V) z ∉ U ∧ ∀ i ∈ s, ∃ t, symMonomial b V t = z i := by
    induction s using Finset.induction_on with
    | empty => exact ⟨v, hv, by simp⟩
    | @insert i s hi ih =>
      obtain ⟨z, hz, hs⟩ := ih
      have hm : z i ∈ Submodule.span ℂ (Set.range (symMonomial b V)) := by
        rw [padMon_span]; trivial
      obtain ⟨w, ⟨t, rfl⟩, hw⟩ := pad_one_replacement U (padSlot a _ z i)
        (Set.range (symMonomial b V)) hm (by simpa using hz)
      refine ⟨Function.update z i (symMonomial b V t), hw, ?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact ⟨t, by simp⟩
      · simpa [Function.update_of_ne (show j ≠ i by rintro rfl; exact hi hj)] using hs j hj
  obtain ⟨z, hz, hs⟩ := aux Finset.univ
  choose x hx using fun i => hs i (Finset.mem_univ i)
  exact ⟨x, by simpa only [padArray, hx] using hz⟩

private def padEll (a D : ℕ) (t : Fin D) (j : Fin a) : ℂ := (t.val : ℂ) ^ j.val

private theorem pad_curve_span {a D : ℕ} (ha : 0 < a) (s : Finset (Fin D))
    (hs : a ≤ s.card) : Submodule.span ℂ (padEll a D '' (s : Set (Fin D))) = ⊤ := by
  classical
  letI : NeZero a := ⟨Nat.ne_of_gt ha⟩
  obtain ⟨T, hTs, hTc⟩ := Finset.exists_subset_card_eq hs
  let e : Fin a ≃ ↥T := Fintype.equivOfCardEq (by simpa using hTc.symm)
  let f : Fin a → ℂ := fun i => ((e i).val.val : ℂ)
  have hf : Function.Injective f := by
    intro i j hij
    apply e.injective
    apply Subtype.ext
    apply Fin.ext
    change ((e i).val.val : ℂ) = ((e j).val.val : ℂ) at hij
    exact_mod_cast hij
  have hdet : (Matrix.vandermonde f).det ≠ 0 := by
    rw [Matrix.det_vandermonde]
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    apply Finset.prod_ne_zero_iff.mpr
    intro j hj
    exact sub_ne_zero.mpr (fun h => (ne_of_gt (Finset.mem_Ioi.mp hj)) (hf h))
  have htop := (Matrix.linearIndependent_rows_of_det_ne_zero hdet
    ).span_eq_top_of_card_eq_finrank (by simp)
  apply top_unique
  rw [← htop]
  apply Submodule.span_mono
  rintro _ ⟨i, rfl⟩
  exact ⟨(e i).val, hTs (e i).property, rfl⟩

private theorem pad_common {a b : ℕ} (ha : 0 < a) (T : Finset (Fin b))
    (hT : T.card = a^2 - (a-1)) (f : Fin a → Fin b → Fin (a^2))
    (hf : ∀ i, Set.InjOn (f i) (T : Set (Fin b))) :
    ∃ t, ∀ i, ∃ j ∈ T, f i j = t := by
  classical
  let C (i : Fin a) := (T.image (f i))ᶜ
  have hc (i : Fin a) : (C i).card ≤ a-1 := by
    dsimp [C]
    rw [Finset.card_compl, Fintype.card_fin, Finset.card_image_of_injOn (hf i), hT]
    omega
  have hlt : (Finset.univ.biUnion C).card < a^2 := calc
    _ ≤ ∑ i : Fin a, (C i).card := Finset.card_biUnion_le
    _ ≤ ∑ _i : Fin a, (a-1) := Finset.sum_le_sum (fun i _ => hc i)
    _ = a*(a-1) := by simp
    _ < a*a := Nat.mul_lt_mul_of_pos_left (by omega) ha
    _ = a^2 := by ring
  obtain ⟨t, ht⟩ : ∃ t, t ∉ Finset.univ.biUnion C := by
    by_contra! hall
    rw [Finset.eq_univ_of_forall hall] at hlt
    simpa using hlt
  refine ⟨t, fun i => Finset.mem_image.mp ?_⟩
  by_contra hn
  exact ht (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_compl.mpr hn⟩)



end Problem
