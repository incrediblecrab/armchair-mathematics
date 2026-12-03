```lean
private noncomputable def bcPalette {a : ℕ} {V : Type u} [AddCommGroup V] [Module ℂ V]
    (y : Fin a → V) {D : ℕ} (t : Fin D) : V :=
  ∑ i, ((t.val : ℂ) ^ i.val) • y i

private theorem bcPalette_span {a D : ℕ} {V : Type u} [AddCommGroup V] [Module ℂ V]
    (y : Fin a → V) (T : Finset (Fin D)) (h : a ≤ T.card) :
    Submodule.span ℂ (Set.range y) ≤ Submodule.span ℂ (bcPalette y '' (T : Set (Fin D))) := by
  classical
  obtain ⟨S, hST, hS⟩ := Finset.exists_subset_card_eq h
  let e := (Fintype.equivFinOfCardEq (α := ↥S) (by simpa using hS : Fintype.card ↥S = a)).symm
  let v (i : Fin a) : ℂ := ((e i).val.val : ℂ)
  have hv : Function.Injective v := by
    intro i j hij
    change (((e i).val.val : ℕ) : ℂ) = (((e j).val.val : ℕ) : ℂ) at hij
    exact e.injective (Subtype.ext (Fin.ext (Nat.cast_injective hij)))
  let M := Matrix.vandermonde v
  have hd : M.det ≠ 0 := by
    rw [Matrix.det_vandermonde]
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    apply Finset.prod_ne_zero_iff.mpr
    intro j hj
    exact sub_ne_zero.mpr (fun he => (Finset.mem_Ioi.mp hj).ne' (hv he))
  have hm := Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hd)
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  have heq : ∑ j, (M⁻¹ i j) • bcPalette y (e j).val = y i := by
    simp only [bcPalette, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_smul]
    change (∑ k, ((M⁻¹ * M) i k) • y k) = y i
    simp [hm, Matrix.one_apply]
  rw [← heq]
  apply Submodule.sum_mem
  intro j _
  apply Submodule.smul_mem
  exact Submodule.subset_span ⟨_, hST (e j).property, rfl⟩

private noncomputable def bcRepr {a b D : ℕ} {V : Type u} (L : Fin D → V)
    (R : Finset (Fin b)) (w : Fin a → Fin b → V) (i : Fin a) : Finset (Fin D) := by
  classical
  exact Finset.univ.filter fun t => ∃ j ∈ R, w i j = L t

private theorem bcRepr_mem {a b D : ℕ} {V : Type u} (L : Fin D → V)
    (R : Finset (Fin b)) (w : Fin a → Fin b → V) (i : Fin a) (t : Fin D) :
    t ∈ bcRepr L R w i ↔ ∃ j ∈ R, w i j = L t := by classical simp [bcRepr]

private theorem bcCommonOrMiss {a : ℕ} (D := a * (a - 1) + 1)
    (hD : D = a * (a - 1) + 1) (A : Fin a → Finset (Fin D)) :
    (∃ t, ∀ i, t ∈ A i) ∨ ∃ i, a ≤ (Finset.univ \ A i).card := by
  classical
  by_contra! h
  have H : Finset.univ = Finset.univ.biUnion (fun i => Finset.univ \ A i) := by
    apply Finset.ext
    intro t
    obtain ⟨i, hi⟩ := h.1 t
    simp [Finset.mem_biUnion, show ∃ i, t ∉ A i from ⟨i,hi⟩]
  have hle : (Finset.univ : Finset (Fin D)).card ≤ a * (a-1) := calc
    _ = _ := congrArg Finset.card H
    _ ≤ _ := Finset.card_biUnion_le
    _ ≤ ∑ _i : Fin a, (a-1) := Finset.sum_le_sum fun i _ => by have := h.2 i; omega
    _ = _ := by simp
  simp at hle
  omega

private def bcChange {a b : ℕ} {V : Type u} (w : Fin a → Fin b → V)
    (i : Fin a) (j : Fin b) (x : V) :=
  Function.update w i (Function.update (w i) j x)

private theorem bcChange_span {a b : ℕ} {V : Type u} [AddCommGroup V] [Module ℂ V]
    (Q : Submodule ℂ (SymPow a (SymPow b V))) (w : Fin a → Fin b → V)
    (i : Fin a) (j : Fin b) (s : Set V) (hx : w i j ∈ Submodule.span ℂ s)
    (hs : ∀ x ∈ s, symMonomial a (SymPow b V)
      (fun r => symMonomial b V (bcChange w i j x r)) ∈ Q) :
    symMonomial a (SymPow b V) (fun r => symMonomial b V (w r)) ∈ Q := by
  classical
  let g := ((assembly_monomialML a (SymPow b V)).toLinearMap
    (fun r => symMonomial b V (w r)) i).comp ((assembly_monomialML b V).toLinearMap (w i) j)
  have hg (x : V) : g x = symMonomial a (SymPow b V)
      (fun r => symMonomial b V (bcChange w i j x r)) := by
    change symMonomial a _ (Function.update _ i (symMonomial b V (Function.update (w i) j x))) = _
    congr 1
    funext r
    by_cases hr : r = i
    · subst r; simp [bcChange]
    · simp [bcChange, Function.update_of_ne hr]
  have hle : Submodule.span ℂ s ≤ Q.comap g :=
    Submodule.span_le.mpr (fun x hx' => show g x ∈ Q by rw [hg]; exact hs x hx')
  have H : g (w i j) ∈ Q := hle hx
  simpa only [hg, bcChange, Function.update_eq_self] using H

private theorem bcRoom {a b D : ℕ} {V : Type u} (L : Fin D → V)
    (R : Finset (Fin b)) (w : Fin a → Fin b → V) (i : Fin a)
    (h : (bcRepr L R w i).card < R.card) :
    ∃ j ∈ R, ∀ x : V, bcRepr L R w i ⊆ bcRepr L R (bcChange w i j x) i := by
  classical
  let A := bcRepr L R w i
  have hA (t : ↥A) := (bcRepr_mem L R w i t.val).mp t.property
  choose r hr he using hA
  let Z := Finset.univ.image r
  have hz : Z.card ≤ A.card := by simpa [Z] using Finset.card_image_le (s := Finset.univ) (f := r)
  have hn : ¬ R ⊆ Z := fun hs => (Nat.not_lt_of_ge ((Finset.card_le_card hs).trans hz)) h
  obtain ⟨j,hj,hjZ⟩ := Finset.not_subset.mp hn
  refine ⟨j,hj,fun x t ht => ?_⟩
  let t' : ↥A := ⟨t, ht⟩
  have hne : r t' ≠ j := fun hh => hjZ (Finset.mem_image.mpr ⟨t', Finset.mem_univ _, hh⟩)
  apply (bcRepr_mem ..).mpr
  exact ⟨r t', hr t', by simpa [bcChange, Function.update_of_ne hne] using he t'⟩

private theorem bcPermute {a b : ℕ} {V : Type u} [AddCommGroup V] [Module ℂ V]
    (w : Fin a → Fin b → V) (e : Fin a → Equiv.Perm (Fin b)) :
    symMonomial a (SymPow b V) (fun i => symMonomial b V (fun j => w i (e i j))) =
      symMonomial a (SymPow b V) (fun i => symMonomial b V (w i)) := by
  congr 1
  funext i
  apply Subtype.ext
  exact Equiv.prod_comp (e i) (fun j => SymmetricAlgebra.ι ℂ V (w i j))

private theorem bcArithmetic (a : ℕ) (ha : 2 ≤ a) :
    a * (a-1) + 1 = (a-1)^2 + a := by
  obtain ⟨n,rfl⟩ : ∃ n, a = n + 2 := ⟨a-2, by omega⟩
  rw [show n + 2 - 1 = n + 1 by omega]
  ring

theorem bounded_core_span (a b : ℕ) (V : Type u) [AddCommGroup V] [Module ℂ V]
    (ha : 2 ≤ a) (y : Fin a → V) : ∃ L : Fin (a * (a - 1) + 1) → V,
      symMonomial a (SymPow b V) (fun i => symMonomial b V (fun _ => y i)) ∈
        Submodule.span ℂ {z : SymPow a (SymPow b V) |
          ∃ (w : Fin a → Fin b → V) (S : Finset (Fin b)),
            z = symMonomial a (SymPow b V) (fun i => symMonomial b V (w i)) ∧
            S.card ≤ (a - 1)^2 ∧
            ∀ j : Fin b, j ∉ S →
              ∃ t : Fin (a * (a - 1) + 1), ∀ i : Fin a, w i j = L t} := by
  classical
  let D := a * (a-1) + 1
  let L : Fin D → V := bcPalette y
  let Y := Submodule.span ℂ (Set.range y)
  let m (w : Fin a → Fin b → V) := symMonomial a (SymPow b V) (fun i => symMonomial b V (w i))
  let good (R : Finset (Fin b)) (w : Fin a → Fin b → V) :=
    ∀ j, j ∉ R → ∃ t, ∀ i, w i j = L t
  let Q : Submodule ℂ (SymPow a (SymPow b V)) := Submodule.span ℂ
    {z | ∃ w R, z = m w ∧ R.card ≤ (a-1)^2 ∧ good R w}
  have hLY (t : Fin D) : L t ∈ Y := by
    apply Submodule.sum_mem
    intro i _
    exact Y.smul_mem _ (Submodule.subset_span (Set.mem_range_self i))
  have main (R : Finset (Fin b)) :
      ∀ w, (∀ i j, w i j ∈ Y) → good R w → m w ∈ Q := by
    induction R using Finset.strongInductionOn with
    | _ R ih =>
      by_cases hsmall : R.card ≤ (a-1)^2
      · exact fun w _ hw => Submodule.subset_span ⟨w, R, rfl, hsmall, hw⟩
      let score (w : Fin a → Fin b → V) := ∑ i, (bcRepr L R w i).card
      have bound (w : Fin a → Fin b → V) : score w ≤ a * D := calc
        _ ≤ ∑ _i : Fin a, D := Finset.sum_le_sum fun i _ => by
          simpa using Finset.card_le_univ (bcRepr L R w i)
        _ = _ := by simp
      have aux (n : ℕ) : ∀ w, a * D - score w = n →
          (∀ i j, w i j ∈ Y) → good R w → m w ∈ Q := by
        induction n using Nat.strong_induction_on with
        | h n rec =>
          intro w hn hw hg
          rcases bcCommonOrMiss D rfl (bcRepr L R w) with ⟨t, ht⟩ | ⟨i, hi⟩
          · have hh (i : Fin a) := (bcRepr_mem ..).mp (ht i)
            choose p hp he using hh
            let i₀ : Fin a := ⟨0, by omega⟩
            let j₀ := p i₀
            have hj₀ : j₀ ∈ R := hp _
            let e (i : Fin a) := Equiv.swap j₀ (p i)
            change symMonomial a _ _ ∈ Q
            rw [← bcPermute w e]
            apply ih (R.erase j₀) (Finset.erase_ssubset hj₀) (fun i j => w i (e i j))
              (fun i j => hw _ _)
            intro j hj
            by_cases hj' : j = j₀
            · subst j
              exact ⟨t, fun i => by simpa [e] using he i⟩
            · have hjR : j ∉ R := fun h => hj (Finset.mem_erase.mpr ⟨hj',h⟩)
              obtain ⟨t', ht'⟩ := hg j hjR
              refine ⟨t', fun i => ?_⟩
              have hjp : j ≠ p i := fun h => hjR (h ▸ hp i)
              simpa [e, Equiv.swap_apply_of_ne_of_ne hj' hjp] using ht' i
          · let T := Finset.univ \ bcRepr L R w i
            have hT : a ≤ T.card := hi
            rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
              Fintype.card_fin] at hi
            have hd : D = (a-1)^2 + a := bcArithmetic a ha
            have hr : (bcRepr L R w i).card < R.card := by omega
            obtain ⟨j,hj,hkeep⟩ := bcRoom L R w i hr
            refine bcChange_span Q w i j (L '' (T : Set (Fin D)))
              ((bcPalette_span y T hT) (hw i j)) ?_
            rintro _ ⟨t,ht,rfl⟩
            let w' := bcChange w i j (L t)
            have inc (r : Fin a) : bcRepr L R w r ⊆ bcRepr L R w' r := by
              by_cases hri : r = i
              · subst r; exact hkeep _
              · simp [w', bcChange, bcRepr, Function.update_of_ne hri]
            have hnew : t ∈ bcRepr L R w' i :=
              (bcRepr_mem ..).mpr ⟨j,hj,by simp [w',bcChange]⟩
            have hlt : score w < score w' := by
              apply Finset.sum_lt_sum (fun r _ => Finset.card_le_card (inc r))
              refine ⟨i,Finset.mem_univ _,Finset.card_lt_card ?_⟩
              exact (Finset.ssubset_iff_of_subset (inc i)).mpr
                ⟨t,hnew,(Finset.mem_sdiff.mp ht).2⟩
            apply rec (a * D - score w') (by have := bound w'; omega) w' rfl
            · intro r k
              by_cases hr' : r = i
              · subst r
                by_cases hk : k = j
                · subst k; simpa [w',bcChange] using hLY t
                · simpa [w',bcChange,Function.update_of_ne hk] using hw i k
              · simpa [w',bcChange,Function.update_of_ne hr'] using hw r k
            · intro k hk
              obtain ⟨t',ht'⟩ := hg k hk
              have hkj : k ≠ j := fun h => hk (h ▸ hj)
              refine ⟨t',fun r => ?_⟩
              by_cases hr' : r = i
              · subst r; simpa [w',bcChange,Function.update_of_ne hkj] using ht' i
              · simpa [w',bcChange,Function.update_of_ne hr'] using ht' r
      exact fun w => aux _ w rfl
  refine ⟨L, main Finset.univ (fun i _ => y i) (fun i _ => ?_) (by simp [good])⟩
  exact Submodule.subset_span (Set.mem_range_self i)

#check Set.injOn_insert
#check Submodule.span_mul_span
#check Submodule.mul_le
#check Finset.prod_induction
#check Fintype.card_le_of_injective
#check Function.Embedding.nonempty_of_card_le
#check Finset.prod_bij
#check Equiv.ofFiberEquiv
```
