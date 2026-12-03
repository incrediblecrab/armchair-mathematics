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
    apply e.injective
    apply Subtype.ext
    apply Fin.ext
    exact_mod_cast hij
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
    simp [Finset.mem_biUnion, hi, show ∃ i, t ∉ A i from ⟨i,hi⟩]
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
  exact (e i).prod_comp (fun j => SymmetricAlgebra.ι ℂ V (w i j))

#check Finset.card_lt_card
#check Finset.sum_lt_sum
#check Nat.findGreatest_spec
#check Nat.le_findGreatest
#check Nat.findGreatest_le
#check Finset.ssubset_iff_subset_ne
#check Equiv.swap_apply_of_ne_of_ne
#check Finset.ssubset_of_subset_of_ssubset
#check Finset.card_sdiff_of_subset
#check Finset.card_le_univ
#check Finset.ssubset_iff_of_subset
```
