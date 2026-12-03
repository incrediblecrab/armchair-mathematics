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


private noncomputable def bcPalette (a D : ℕ) {V : Type u} [AddCommGroup V] [Module ℂ V]
    (y : Fin a → V) (t : Fin D) : V :=
  ∑ j : Fin a, ((t.val : ℂ) ^ j.val) • y j

private theorem bcPaletteSpans {a D : ℕ} {V : Type u} [AddCommGroup V] [Module ℂ V]
    (y : Fin a → V) (A : Finset (Fin D)) (hA : a ≤ A.card) :
    Submodule.span ℂ (Set.range y) ≤ Submodule.span ℂ (bcPalette a D y '' (A : Set (Fin D))) := by
  classical
  obtain ⟨B, hBA, hB⟩ := Finset.exists_subset_card_eq hA
  let e : Fin a ≃ ↥B := (Fintype.equivFinOfCardEq (by simpa using hB : Fintype.card ↥B = a)).symm
  let t (i : Fin a) : Fin D := (e i).val
  have ht : Function.Injective t := fun _ _ h => e.injective (Subtype.ext h)
  let M := Matrix.vandermonde (fun i : Fin a => ((t i).val : ℂ))
  have hd : IsUnit M.det := by
    apply isUnit_iff_ne_zero.mpr
    rw [show M.det = _ from Matrix.det_vandermonde _]
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    apply Finset.prod_ne_zero_iff.mpr
    intro j hj
    apply sub_ne_zero.mpr
    intro he
    have hij : i < j := by simpa using hj
    have hval : (t j).val = (t i).val := by exact_mod_cast he
    exact hij.ne (ht (Fin.ext hval)).symm
  apply Submodule.span_le.mpr
  rintro _ ⟨j, rfl⟩
  have heq : ∑ i : Fin a, M⁻¹ j i • bcPalette a D y (t i) = y j := by
    calc
      _ = ∑ k : Fin a, ∑ i : Fin a, (M⁻¹ j i * M i k) • y k := by
        simp only [bcPalette, Finset.smul_sum, smul_smul]
        exact Finset.sum_comm
      _ = ∑ k : Fin a, (M⁻¹ * M) j k • y k := by
        simp only [Matrix.mul_apply, Finset.sum_smul]
      _ = _ := by
        rw [Matrix.nonsing_inv_mul M hd]
        simp [Matrix.one_apply, ite_smul]
  rw [← heq]
  apply Submodule.sum_mem
  intro i _
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨t i, hBA (e i).property, rfl⟩)

private theorem bcRawUpdate {n : ℕ} {V : Type u} [AddCommGroup V] [Module ℂ V]
    (v : Fin n → V) (j : Fin n) (x : V) :
    symMonomialRaw n V (Function.update v j x) =
      SymmetricAlgebra.ι ℂ V x * ∏ k ∈ Finset.univ \ {j}, SymmetricAlgebra.ι ℂ V (v k) := by
  classical
  calc
    _ = ∏ k, Function.update (fun k => SymmetricAlgebra.ι ℂ V (v k)) j
        (SymmetricAlgebra.ι ℂ V x) k := by
      apply Finset.prod_congr rfl
      intro k _
      by_cases h : k = j <;> simp [h, Function.update_of_ne]
    _ = _ := Finset.prod_update_of_mem (Finset.mem_univ j) _ _

private noncomputable def bcSlot {n : ℕ} {V : Type u} [AddCommGroup V] [Module ℂ V]
    (v : Fin n → V) (j : Fin n) : V →ₗ[ℂ] SymPow n V where
  toFun x := symMonomial n V (Function.update v j x)
  map_add' x z := by
    apply Subtype.ext
    change symMonomialRaw _ _ _ = symMonomialRaw _ _ _ + symMonomialRaw _ _ _
    simp only [bcRawUpdate, map_add, add_mul]
  map_smul' c x := by
    apply Subtype.ext
    change symMonomialRaw _ _ _ = c • symMonomialRaw _ _ _
    simp only [bcRawUpdate, map_smul, smul_mul_assoc]

private noncomputable def bcGrid {a b : ℕ} {V : Type u} [AddCommGroup V] [Module ℂ V]
    (w : Fin a → Fin b → V) : SymPow a (SymPow b V) :=
  symMonomial a (SymPow b V) (fun i => symMonomial b V (w i))

private theorem bcChoose {a b D : ℕ} {V : Type u} [AddCommGroup V] [Module ℂ V]
    (N : Submodule ℂ (SymPow a (SymPow b V))) (w : Fin a → Fin b → V)
    (i : Fin a) (j : Fin b) (A : Finset (Fin D)) (L : Fin D → V)
    (hx : w i j ∈ Submodule.span ℂ (L '' (A : Set (Fin D)))) (hw : bcGrid w ∉ N) :
    ∃ t ∈ A, bcGrid (Function.update w i (Function.update (w i) j (L t))) ∉ N := by
  classical
  let F := (bcSlot (fun k => symMonomial b V (w k)) i).comp (bcSlot (w i) j)
  have hF (x : V) : F x = bcGrid (Function.update w i (Function.update (w i) j x)) := by
    change symMonomial a _ _ = symMonomial a _ _
    congr 1
    funext k
    by_cases h : k = i <;> simp [h, Function.update_of_ne]
  by_contra! h
  have hle : Submodule.span ℂ (L '' (A : Set (Fin D))) ≤ N.comap F := by
    apply Submodule.span_le.mpr
    rintro _ ⟨t, ht, rfl⟩
    change F (L t) ∈ N
    rw [hF]
    exact h t ht
  have hh : F (w i j) ∈ N := hle hx
  rw [hF] at hh
  exact hw (by simpa using hh)

private theorem bcCommon {a D : ℕ} (hD : a * (a - 1) < D) (A : Fin a → Finset (Fin D))
    (hA : ∀ i, (A i)ᶜ.card ≤ a - 1) : ∃ t, ∀ i, t ∈ A i := by
  classical
  by_contra! h
  have heq : Finset.univ.biUnion (fun i => (A i)ᶜ) = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro t
    obtain ⟨i, hi⟩ := h t
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_compl.mpr hi⟩
  have hc := Finset.card_biUnion_le (s := Finset.univ) (t := fun i => (A i)ᶜ)
  rw [heq] at hc
  have hs := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin a))) (fun i _ => hA i)
  simpa using (not_le_of_gt hD) (by simpa using hc.trans hs)



end Problem
