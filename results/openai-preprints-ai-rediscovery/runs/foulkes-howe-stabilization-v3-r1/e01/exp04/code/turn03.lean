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

private noncomputable def padArray {a b : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    (x : Fin a → Fin b → V) : SymPow a (SymPow b V) :=
  symMonomial a (SymPow b V) (fun i => symMonomial b V (x i))

private theorem pad_color_row {a b D : ℕ} [NeZero D]
    {E : Type*} [AddCommGroup E] [Module ℂ E] (ell : Fin D → E)
    (hcurve : ∀ s : Finset (Fin D), a ≤ s.card → Submodule.span ℂ (ell '' (s : Set _)) = ⊤)
    (v : Fin b → E) (W : Submodule ℂ (SymPow b E)) (hv : symMonomial b E v ∉ W)
    (T : Finset (Fin b)) (hT : a + T.card ≤ D + 1) :
    ∃ (z : Fin b → E) (f : Fin b → Fin D), symMonomial b E z ∉ W ∧
      (∀ j, j ∉ T → z j = v j) ∧ (∀ j ∈ T, z j = ell (f j)) ∧
      Set.InjOn f (T : Set (Fin b)) := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨v, fun _ => 0, hv, by simp, by simp, by simp⟩
  | @insert j s hj ih =>
    simp only [Finset.card_insert_of_notMem hj] at hT
    obtain ⟨z, f, hz, ho, he, hi⟩ := ih (by omega)
    have hcard : a ≤ (s.image f)ᶜ.card := by
      rw [Finset.card_compl, Fintype.card_fin, Finset.card_image_of_injOn hi]
      omega
    have hm : z j ∈ Submodule.span ℂ (ell '' (↑(s.image f)ᶜ : Set (Fin D))) := by
      rw [hcurve _ hcard]; trivial
    obtain ⟨_, ⟨t, ht, rfl⟩, hw⟩ := pad_one_replacement W (padSlot b E z j) _ hm
      (by simpa using hz)
    have htn : t ∉ s.image f := Finset.mem_compl.mp ht
    refine ⟨Function.update z j (ell t), Function.update f j t, hw, ?_, ?_, ?_⟩
    · intro k hk
      have hkj : k ≠ j := fun h => hk (h ▸ Finset.mem_insert_self _ _)
      rw [Function.update_of_ne hkj]
      exact ho k (fun h => hk (Finset.mem_insert_of_mem h))
    · intro k hk
      by_cases hkj : k = j
      · subst k; simp
      · simpa [Function.update_of_ne hkj] using he k ((Finset.mem_insert.mp hk).resolve_left hkj)
    · intro k hk l hl hkl
      by_cases hkj : k = j
      · subst k
        by_cases hlj : l = j
        · exact hlj.symm
        · have hh : t = f l := by simpa [Function.update_of_ne hlj] using hkl
          exact (htn (Finset.mem_image.mpr
            ⟨l, (Finset.mem_insert.mp hl).resolve_left hlj, hh.symm⟩)).elim
      · by_cases hlj : l = j
        · subst l
          have hh : f k = t := by simpa [Function.update_of_ne hkj] using hkl
          exact (htn (Finset.mem_image.mpr
            ⟨k, (Finset.mem_insert.mp hk).resolve_left hkj, hh⟩)).elim
        · exact hi ((Finset.mem_insert.mp hk).resolve_left hkj)
            ((Finset.mem_insert.mp hl).resolve_left hlj)
            (by simpa [Function.update_of_ne hkj, Function.update_of_ne hlj] using hkl)

private theorem padArray_update {a b : ℕ} {E : Type*} [AddCommGroup E] [Module ℂ E]
    (x : Fin a → Fin b → E) (i : Fin a) (r : Fin b → E) :
    padArray (Function.update x i r) =
      padSlot a _ (fun k => symMonomial b E (x k)) i (symMonomial b E r) := by
  classical
  simp only [padArray, padSlot_apply]
  congr 1
  funext k
  by_cases hk : k = i
  · subst k; simp
  · simp [Function.update_of_ne hk]

private theorem pad_color_rows {a b D : ℕ} [NeZero D]
    {E : Type*} [AddCommGroup E] [Module ℂ E] (ell : Fin D → E)
    (hcurve : ∀ s : Finset (Fin D), a ≤ s.card → Submodule.span ℂ (ell '' (s : Set _)) = ⊤)
    (x : Fin a → Fin b → E) (U : Submodule ℂ (SymPow a (SymPow b E))) (hx : padArray x ∉ U)
    (T : Finset (Fin b)) (hT : a + T.card ≤ D + 1) :
    ∃ (y : Fin a → Fin b → E) (f : Fin a → Fin b → Fin D), padArray y ∉ U ∧
      (∀ i j, j ∉ T → y i j = x i j) ∧ (∀ i j, j ∈ T → y i j = ell (f i j)) ∧
      ∀ i, Set.InjOn (f i) (T : Set (Fin b)) := by
  classical
  have aux (A : Finset (Fin a)) : ∃ y : Fin a → Fin b → E, padArray y ∉ U ∧
      (∀ i j, j ∉ T → y i j = x i j) ∧ ∀ i ∈ A, ∃ f : Fin b → Fin D,
        (∀ j ∈ T, y i j = ell (f j)) ∧ Set.InjOn f (T : Set (Fin b)) := by
    induction A using Finset.induction_on with
    | empty => exact ⟨x, hx, by simp, by simp⟩
    | @insert i A hi ih =>
      obtain ⟨y, hy, ho, hf⟩ := ih
      let L := padSlot a _ (fun k => symMonomial b E (y k)) i
      have hw : symMonomial b E (y i) ∉ U.comap L := by
        change L (symMonomial b E (y i)) ∉ U
        simpa [L, padArray] using hy
      obtain ⟨z, f, hz, hzo, hze, hzi⟩ :=
        pad_color_row ell hcurve (y i) (U.comap L) hw T hT
      refine ⟨Function.update y i z, ?_, ?_, ?_⟩
      · rw [padArray_update]; exact hz
      · intro k j hj
        by_cases hk : k = i
        · subst k; simpa using (hzo j hj).trans (ho i j hj)
        · simpa [Function.update_of_ne hk] using ho k j hj
      · intro k hk
        by_cases hki : k = i
        · subst k; exact ⟨f, by simpa using hze, hzi⟩
        · simpa [Function.update_of_ne hki] using hf k ((Finset.mem_insert.mp hk).resolve_left hki)
  obtain ⟨y, hy, ho, hf⟩ := aux Finset.univ
  choose f he hi using fun i => hf i (Finset.mem_univ i)
  exact ⟨y, f, hy, ho, he, hi⟩

private theorem pad_row_perm {n : ℕ} {E : Type*} [AddCommGroup E] [Module ℂ E]
    (e : Equiv.Perm (Fin n)) (v : Fin n → E) :
    symMonomial n E (fun j => v (e j)) = symMonomial n E v := by
  apply Subtype.ext
  exact e.prod_comp (fun j => SymmetricAlgebra.ι ℂ E (v j))

#check Equiv.swap_apply_of_ne_of_ne
#check Finset.card_erase_lt_of_mem



end Problem
