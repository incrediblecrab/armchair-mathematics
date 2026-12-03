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
    by_cases h : k = i <;> simp [h, Function.update_of_ne] <;> rfl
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
  exact (not_le_of_gt hD) (by simpa using hc.trans hs)

private noncomputable def bcLabels {b D : ℕ} {V : Type u}
    (R : Finset (Fin b)) (L : Fin D → V) (v : Fin b → V) : Finset (Fin D) := by
  classical
  exact Finset.univ.filter (fun t => ∃ j ∈ R, v j = L t)

private theorem bcMemLabels {b D : ℕ} {V : Type u} {R : Finset (Fin b)}
    {L : Fin D → V} {v : Fin b → V} {t : Fin D} :
    t ∈ bcLabels R L v ↔ ∃ j ∈ R, v j = L t := by
  classical
  simp [bcLabels]

private theorem bcSpare {b D : ℕ} {V : Type u} (R : Finset (Fin b))
    (L : Fin D → V) (v : Fin b → V) (h : (bcLabels R L v).card < R.card) :
    ∃ j ∈ R, ∀ t ∈ bcLabels R L v, ∃ k ∈ R, k ≠ j ∧ v k = L t := by
  classical
  let A := bcLabels R L v
  have hrep (t : ↥A) : ∃ j ∈ R, v j = L t.val := bcMemLabels.mp t.property
  choose f hf hv using hrep
  let F := Finset.univ.image f
  have hc : F.card < R.card := calc
    _ ≤ (Finset.univ : Finset ↥A).card := Finset.card_image_le
    _ = A.card := by simp
    _ < _ := h
  have hn : ¬ R ⊆ F := fun hs => (Nat.not_le_of_lt hc) (Finset.card_le_card hs)
  obtain ⟨j, hj, hjF⟩ := Finset.not_subset.mp hn
  refine ⟨j, hj, ?_⟩
  intro t ht
  let t' : ↥A := ⟨t, ht⟩
  have hne : f t' ≠ j := fun he => hjF (Finset.mem_image.mpr ⟨t', Finset.mem_univ _, he⟩)
  exact ⟨f t', hf _, hne, hv _⟩

private theorem bcBest {X : Type*} (Q : X → Prop) (s : X → ℕ) {n : ℕ}
    (hb : ∀ x, s x ≤ n) {x₀ : X} (hx₀ : Q x₀) :
    ∃ x, Q x ∧ ∀ z, Q z → s z ≤ s x := by
  classical
  let A := (Finset.range (n+1)).filter (fun m => ∃ x, Q x ∧ s x = m)
  have hm (x) (hx : Q x) : s x ∈ A :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hb x)), x, hx, rfl⟩
  obtain ⟨m, hmA, hmax⟩ := Finset.exists_max_image A id ⟨_, hm _ hx₀⟩
  obtain ⟨x, hx, he⟩ := (Finset.mem_filter.mp hmA).2
  exact ⟨x, hx, fun z hz => by rw [he]; exact hmax _ (hm z hz)⟩

private theorem bcRich {a b D : ℕ} {V : Type u} (R : Finset (Fin b)) (L : Fin D → V)
    (Q : (Fin a → Fin b → V) → Prop) (w₀ : Fin a → Fin b → V) (h₀ : Q w₀)
    (hstep : ∀ w, Q w → ∀ i j, j ∈ R → ∀ A : Finset (Fin D), a ≤ A.card →
      ∃ t ∈ A, Q (Function.update w i (Function.update (w i) j (L t))))
    (hcard : D < R.card + a) :
    ∃ w, Q w ∧ ∀ i, (bcLabels R L (w i))ᶜ.card ≤ a - 1 := by
  classical
  let score (w : Fin a → Fin b → V) := ∑ i, (bcLabels R L (w i)).card
  have hb (w) : score w ≤ a * D := calc
    _ ≤ ∑ _ : Fin a, D := Finset.sum_le_sum fun i _ => by
      simpa using (Finset.card_le_univ (bcLabels R L (w i)))
    _ = _ := by simp
  obtain ⟨w, hw, hmax⟩ := bcBest Q score hb h₀
  refine ⟨w, hw, ?_⟩
  intro i
  let A := bcLabels R L (w i)
  change Aᶜ.card ≤ a - 1
  by_contra! h
  have ha : a ≤ Aᶜ.card := by omega
  have hh : A.card < R.card := by
    have hc := Finset.card_compl A
    have hu := Finset.card_le_univ A
    simp only [Fintype.card_fin] at hc hu
    have := i.isLt
    omega
  obtain ⟨j, hj, hkeep⟩ := bcSpare R L (w i) hh
  obtain ⟨t, ht, hw'⟩ := hstep w hw i j hj Aᶜ ha
  let v' := Function.update (w i) j (L t)
  let w' := Function.update w i v'
  have hsub : A ⊆ bcLabels R L v' := by
    intro q hq
    obtain ⟨k, hk, hkj, he⟩ := hkeep q hq
    exact bcMemLabels.mpr ⟨k, hk, by simpa [v', Function.update_of_ne hkj] using he⟩
  have hnew : t ∈ bcLabels R L v' := bcMemLabels.mpr ⟨j, hj, by simp [v']⟩
  have hlt : A.card < (bcLabels R L v').card := by
    apply Finset.card_lt_card
    exact Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun he =>
      (Finset.mem_compl.mp ht) (he ▸ hnew)⟩
  have hi : (bcLabels R L (w i)).card < (bcLabels R L (w' i)).card := by
    simpa [w', A] using hlt
  have hall (k) : (bcLabels R L (w k)).card ≤ (bcLabels R L (w' k)).card := by
    by_cases hki : k = i
    · subst k
      exact hi.le
    · simp [w', Function.update_of_ne hki]
  have hs : score w < score w' :=
    Finset.sum_lt_sum (fun k _ => hall k) ⟨i, Finset.mem_univ _, hi⟩
  exact (not_lt_of_ge (hmax w' hw')) hs

theorem bounded_core_span (a b : ℕ) (V : Type u) [AddCommGroup V] [Module ℂ V]
    (ha : 2 ≤ a) (y : Fin a → V) :
    ∃ L : Fin (a * (a - 1) + 1) → V,
      symMonomial a (SymPow b V) (fun i => symMonomial b V (fun _ => y i)) ∈
        Submodule.span ℂ {z : SymPow a (SymPow b V) |
          ∃ (w : Fin a → Fin b → V) (S : Finset (Fin b)),
            z = symMonomial a (SymPow b V) (fun i => symMonomial b V (w i)) ∧
            S.card ≤ (a - 1) ^ 2 ∧
            ∀ j : Fin b, j ∉ S →
              ∃ t : Fin (a * (a - 1) + 1), ∀ i : Fin a, w i j = L t} := by
  classical
  let D := a * (a - 1) + 1
  let L := bcPalette a D y
  let Y := Submodule.span ℂ (Set.range y)
  let Good (R : Finset (Fin b)) (w : Fin a → Fin b → V) :=
    ∀ j, j ∉ R → ∃ t : Fin D, ∀ i, w i j = L t
  let N := Submodule.span ℂ {z : SymPow a (SymPow b V) |
    ∃ (w : Fin a → Fin b → V) (R : Finset (Fin b)),
      z = bcGrid w ∧ R.card ≤ (a - 1)^2 ∧ Good R w}
  have hL (t : Fin D) : L t ∈ Y := by
    apply Y.sum_mem
    intro i _
    exact Y.smul_mem _ (Submodule.subset_span (Set.mem_range_self i))
  have hD : D = (a - 1)^2 + a := by
    obtain ⟨p, hp⟩ : ∃ p, a = p + 1 := ⟨a - 1, by omega⟩
    dsimp [D]
    rw [hp]
    simp
    <;> ring
  have H (R : Finset (Fin b)) :
      ∀ w : Fin a → Fin b → V, (∀ i j, w i j ∈ Y) → Good R w → bcGrid w ∈ N := by
    refine Finset.strongInductionOn R ?_
    intro R ih w hw hg
    by_cases hs : R.card ≤ (a - 1)^2
    · exact Submodule.subset_span ⟨w, R, rfl, hs, hg⟩
    by_contra hbad
    let Q (z : Fin a → Fin b → V) := bcGrid z ∉ N ∧ (∀ i j, z i j ∈ Y) ∧ Good R z
    have hstep : ∀ z, Q z → ∀ i j, j ∈ R → ∀ A : Finset (Fin D), a ≤ A.card →
        ∃ t ∈ A, Q (Function.update z i (Function.update (z i) j (L t))) := by
      intro z hz i j hj A hA
      obtain ⟨t, ht, hn⟩ := bcChoose N z i j A L (bcPaletteSpans y A hA (hz.2.1 i j)) hz.1
      refine ⟨t, ht, hn, ?_, ?_⟩
      · intro k l
        by_cases hki : k = i
        · subst k
          by_cases hlj : l = j
          · subst l
            simpa using hL t
          · simpa [Function.update_of_ne hlj] using hz.2.1 i l
        · simpa [Function.update_of_ne hki] using hz.2.1 k l
      · intro l hl
        have hlj : l ≠ j := fun he => hl (he ▸ hj)
        obtain ⟨q, hq⟩ := hz.2.2 l hl
        refine ⟨q, fun k => ?_⟩
        by_cases hki : k = i
        · subst k
          simpa [Function.update_of_ne hlj] using hq i
        · simpa [Function.update_of_ne hki] using hq k
    obtain ⟨z, hz, hrows⟩ := bcRich R L Q w ⟨hbad, hw, hg⟩ hstep (by omega)
    obtain ⟨t, hall⟩ := bcCommon (a := a) (D := D) (Nat.lt_succ_self _)
      (fun i => bcLabels R L (z i)) hrows
    have hrep (i : Fin a) : ∃ j ∈ R, z i j = L t := bcMemLabels.mp (hall i)
    choose p hp he using hrep
    obtain ⟨j₀, hj₀⟩ := Finset.card_pos.mp (show 0 < R.card by omega)
    let e (i : Fin a) := Equiv.swap j₀ (p i)
    let z' (i : Fin a) (j : Fin b) := z i (e i j)
    have hgrid : bcGrid z' = bcGrid z := by
      apply congrArg (symMonomial a (SymPow b V))
      funext i
      apply Subtype.ext
      exact Equiv.prod_comp (e i) (fun j => SymmetricAlgebra.ι ℂ V (z i j))
    apply hz.1
    rw [← hgrid]
    apply ih (R.erase j₀) (Finset.erase_ssubset hj₀) z' (fun i j => hz.2.1 i (e i j))
    intro j hj
    by_cases heq : j = j₀
    · subst j
      exact ⟨t, fun i => by simpa [z', e] using he i⟩
    · have hnot : j ∉ R := fun hmem => hj (Finset.mem_erase.mpr ⟨heq, hmem⟩)
      obtain ⟨q, hq⟩ := hz.2.2 j hnot
      refine ⟨q, fun i => ?_⟩
      have hne : j ≠ p i := fun h => hnot (h ▸ hp i)
      simpa [z', e, Equiv.swap_apply_of_ne_of_ne heq hne] using hq i
  refine ⟨L, H Finset.univ (fun i _ => y i) (fun i _ => ?_) (by simp [Good])⟩
  exact Submodule.subset_span (Set.mem_range_self i)



end Problem
