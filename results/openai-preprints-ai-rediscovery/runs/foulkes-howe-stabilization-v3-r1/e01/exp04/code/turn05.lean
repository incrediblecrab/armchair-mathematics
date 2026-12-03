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
      by_cases hji : j = i
      · subst j; exact ⟨t, by simp⟩
      · simpa [Function.update_of_ne hji] using hs j ((Finset.mem_insert.mp hj).resolve_left hji)
  obtain ⟨z, hz, hs⟩ := aux Finset.univ
  choose x hx using fun i => hs i (Finset.mem_univ i)
  exact ⟨x, by simpa only [padArray, hx] using hz⟩

private def padEll (a D : ℕ) (t : Fin D) (j : Fin a) : ℂ := (t.val : ℂ) ^ j.val

private theorem pad_curve_span {a D : ℕ} (ha : 0 < a) (s : Finset (Fin D))
    (hs : a ≤ s.card) : Submodule.span ℂ (padEll a D '' (s : Set (Fin D))) = ⊤ := by
  classical
  let : NeZero a := ⟨Nat.ne_of_gt ha⟩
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
    simp at hlt
  refine ⟨t, fun i => Finset.mem_image.mp ?_⟩
  by_contra hn
  exact ht (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_compl.mpr hn⟩)

private theorem pad_row_perm {n : ℕ} {E : Type*} [AddCommGroup E] [Module ℂ E]
    (e : Equiv.Perm (Fin n)) (v : Fin n → E) :
    symMonomial n E (fun j => v (e j)) = symMonomial n E v := by
  apply Subtype.ext
  exact Equiv.prod_comp e (fun j => SymmetricAlgebra.ι ℂ E (v j))

private theorem pad_step {a b : ℕ} (ha : 2 ≤ a) (J : Finset (Fin b)) (hJ : a^2 < J.card)
    (x : Fin a → Fin b → Fin a → ℂ) (c : Fin b → Fin (a^2))
    (U : Submodule ℂ (SymPow a (SymPow b (Fin a → ℂ)))) (hx : padArray x ∉ U)
    (hc : ∀ i j, j ∉ J → x i j = padEll a (a^2) (c j)) :
    ∃ (K : Finset (Fin b)) (y : Fin a → Fin b → Fin a → ℂ) (g : Fin b → Fin (a^2)),
      K.card < J.card ∧ padArray y ∉ U ∧ ∀ i j, j ∉ K → y i j = padEll a (a^2) (g j) := by
  classical
  have ha0 : 0 < a := by omega
  let : NeZero (a^2) := ⟨by positivity⟩
  have haa : a ≤ a^2 := by simpa [sq] using Nat.le_mul_of_pos_right a ha0
  obtain ⟨T, hTJ, hT⟩ := Finset.exists_subset_card_eq (show a^2 - (a-1) ≤ J.card by omega)
  obtain ⟨y, f, hy, ho, he, hi⟩ := pad_color_rows (padEll a (a^2)) (pad_curve_span ha0)
    x U hx T (by omega)
  obtain ⟨t, ht⟩ := pad_common ha0 T hT f hi
  choose q hqT hq using ht
  obtain ⟨p, hp⟩ := Finset.card_pos.mp (show 0 < T.card by omega)
  let z := fun i j => y i (Equiv.swap p (q i) j)
  have hz : padArray z = padArray y := by
    unfold padArray
    congr 1
    funext i
    exact pad_row_perm (Equiv.swap p (q i)) (y i)
  refine ⟨J.erase p, z, Function.update c p t, Finset.card_erase_lt_of_mem (hTJ hp),
    hz ▸ hy, ?_⟩
  intro i j hj
  by_cases hjp : j = p
  · subst j
    simpa [z, hq] using he i (q i) (hqT i)
  · have hn : j ∉ J := fun h => hj (Finset.mem_erase.mpr ⟨hjp, h⟩)
    have hnjq : j ≠ q i := by rintro rfl; exact hn (hTJ (hqT i))
    simpa [z, Equiv.swap_apply_of_ne_of_ne hjp hnjq, Function.update_of_ne hjp] using
      (ho i j (fun h => hn (hTJ h))).trans (hc i j hn)

private def padGood (a b : ℕ) (V : Type*) [AddCommGroup V] [Module ℂ V] :
    Set (SymPow a (SymPow b V)) :=
  {z | ∃ (x : Fin a → Fin b → V) (J S : Finset (Fin b)) (w : V),
      Disjoint J S ∧ (a - 1) * J.card ≤ S.card ∧
      (∀ j : Fin b, j ∉ J → ∀ i i' : Fin a, x i j = x i' j) ∧
      (∀ j ∈ S, ∀ i : Fin a, x i j = w) ∧ z = padArray x}

private theorem pad_finish {a b : ℕ} (ha : 2 ≤ a) (hb : a ^ 6 + 6 ≤ b)
    (J : Finset (Fin b)) (hJ : J.card ≤ a^2)
    (x : Fin a → Fin b → Fin a → ℂ) (c : Fin b → Fin (a^2))
    (hc : ∀ i j, j ∉ J → x i j = padEll a (a^2) (c j)) :
    padArray x ∈ padGood a b (Fin a → ℂ) := by
  classical
  have ha0 : 0 < a := by omega
  let : NeZero (a^2) := ⟨by positivity⟩
  have h1 : a^2*((a-1)*J.card) ≤ a^5 := calc
    _ ≤ a^2*(a*a^2) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.sub_le _ _) hJ)
    _ = _ := by ring
  have h2 : a^2 ≤ a^5 := Nat.pow_le_pow_right ha0 (by decide)
  have h3 : a^5 + a^5 ≤ a^6 := calc
    _ = a^5*2 := by omega
    _ ≤ a^5*a := Nat.mul_le_mul_left _ ha
    _ = _ := by ring
  have hnc : (Finset.univ : Finset (Fin (a^2))).card * ((a-1)*J.card) ≤ Jᶜ.card := by
    rw [Finset.card_univ, Fintype.card_fin, Finset.card_compl, Fintype.card_fin]
    omega
  obtain ⟨t, _, ht⟩ := Finset.exists_le_card_fiber_of_mul_le_card_of_maps_to (f := c)
    (fun j (_ : j ∈ Jᶜ) => Finset.mem_univ _) Finset.univ_nonempty hnc
  refine ⟨x, J, Jᶜ.filter (fun j => c j = t), padEll a (a^2) t, ?_, ht, ?_, ?_, rfl⟩
  · exact Finset.disjoint_left.mpr (fun j hj h => Finset.mem_compl.mp (Finset.mem_filter.mp h).1 hj)
  · exact fun j hj i i' => (hc i j hj).trans (hc i' j hj).symm
  · intro j hj i
    obtain ⟨hm, he⟩ := Finset.mem_filter.mp hj
    rw [hc i j (Finset.mem_compl.mp hm), he]

theorem padded_monomials_span (a b : ℕ) (ha : 2 ≤ a) (hb : a ^ 6 + 6 ≤ b) :
    let V := Fin a → ℂ
    Submodule.span ℂ {z : SymPow a (SymPow b V) |
      ∃ (x : Fin a → Fin b → V) (J S : Finset (Fin b)) (w : V),
        Disjoint J S ∧ (a - 1) * J.card ≤ S.card ∧
        (∀ j : Fin b, j ∉ J → ∀ i i' : Fin a, x i j = x i' j) ∧
        (∀ j ∈ S, ∀ i : Fin a, x i j = w) ∧
        z = symMonomial a (SymPow b V) (fun i => symMonomial b V (x i))} = ⊤ := by
  classical
  change Submodule.span ℂ (padGood a b (Fin a → ℂ)) = ⊤
  by_contra hn
  let U := Submodule.span ℂ (padGood a b (Fin a → ℂ))
  have aux (n : ℕ) : ∀ (J : Finset (Fin b)), J.card = n →
      ∀ (x : Fin a → Fin b → Fin a → ℂ) (c : Fin b → Fin (a^2)), padArray x ∉ U →
      (∀ i j, j ∉ J → x i j = padEll a (a^2) (c j)) → False := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro J hnJ x c hx hc
      by_cases hJ : J.card ≤ a^2
      · exact hx (Submodule.subset_span (pad_finish ha hb J hJ x c hc))
      · obtain ⟨K, y, g, hk, hy, hg⟩ := pad_step ha J (by omega) x c U hx hc
        exact ih K.card (by omega) K rfl y g hy hg
  obtain ⟨x, hx⟩ := pad_bad_array U hn
  have ha0 : 0 < a := by omega
  let : NeZero (a^2) := ⟨by positivity⟩
  exact aux _ Finset.univ rfl x (fun _ => 0) hx (by simp)



end Problem
