```lean
/-- Over characteristic two, a Boolean sum with as many factors as witness
blocks is a determinant if each factor is additive across the blocks. Within
a block the functions `a j i` may be arbitrary. Taking `D i = Bool` gives
one bit per block; `R` may itself be a polynomial ring. -/
theorem sum_block_additive_product_eq_det
    {I R : Type*} [Fintype I] [DecidableEq I] [CommRing R] [CharP R 2]
    (D : I → Type*) [∀ i, Fintype (D i)]
    (hD : ∀ i, (Fintype.card (D i) : R) = 0)
    (b : I → R) (a : I → (i : I) → D i → R) :
    (∑ e : (i : I) → D i, ∏ j, (b j + ∑ i, a j i (e i))) =
      (Matrix.of fun j i => ∑ x : D i, a j i x).det := by
  classical
  let w (e : (i : I) → D i) (j : I) (u : Option I) : R :=
    match u with
    | none => b j
    | some i => a j i (e i)
  let c (φ : I → Option I) : R :=
    ∏ j, if φ j = none then b j else 1
  let t (φ : I → Option I) (i : I) (x : D i) : R :=
    ∏ j, if φ j = some i then a j i x else 1
  let v (φ : I → Option I) : R :=
    c φ * ∏ i, ∑ x : D i, t φ i x
  have hgroup (e : (i : I) → D i) (φ : I → Option I) :
      (∏ j, w e j (φ j)) = c φ * ∏ i, t φ i (e i) := by
    have hswap :
        (∏ i, ∏ j, if φ j = some i then a j i (e i) else 1) =
          ∏ j, ∏ i, if φ j = some i then a j i (e i) else 1 :=
      Finset.prod_comm
    dsimp only [c, t]
    rw [hswap, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro j _
    cases hj : φ j <;> simp [w, hj]
  have hval (φ : I → Option I) :
      (∑ e : (i : I) → D i, ∏ j, w e j (φ j)) = v φ := by
    simp only [hgroup, v, Fintype.prod_sum, Finset.mul_sum]
  let enc (σ : Equiv.Perm I) : I → Option I := fun j => some (σ.symm j)
  have henc : Function.Injective enc := by
    intro σ τ h
    have hh : σ.symm = τ.symm := by
      ext j
      exact Option.some.inj (congrFun h j)
    simpa using congrArg (fun u : Equiv.Perm I => u.symm) hh
  have hzero (φ : I → Option I) (hφ : φ ∉ Finset.univ.image enc) :
      v φ = 0 := by
    have hmiss : ∃ i, ∀ j, φ j ≠ some i := by
      by_contra! hall
      choose g hg using hall
      have hinj : Function.Injective g := by
        intro i j hij
        exact Option.some.inj ((hg i).symm.trans ((congrArg φ hij).trans (hg j)))
      have hsurj : Function.Surjective g := by
        first
        | exact Finite.surjective_of_injective hinj
        | exact Finite.injective_iff_surjective.mp hinj
      let u : Equiv.Perm I := Equiv.ofBijective g ⟨hinj, hsurj⟩
      apply hφ
      refine Finset.mem_image.mpr ⟨u, Finset.mem_univ _, ?_⟩
      funext j
      have hx : g (u.symm j) = j := u.apply_symm_apply j
      exact (hg (u.symm j)).symm.trans (congrArg φ hx)
    obtain ⟨i, hi⟩ := hmiss
    change c φ * (∏ k, ∑ x : D k, t φ k x) = 0
    apply mul_eq_zero_of_right
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [t, hi, hD]
  have hperm (σ : Equiv.Perm I) :
      v (enc σ) = ∏ i, ∑ x : D i, a (σ i) i x := by
    have heq (j i : I) : σ.symm j = i ↔ j = σ i := by
      constructor
      · intro h
        rw [← h, σ.apply_symm_apply]
      · rintro rfl
        exact σ.symm_apply_apply _
    simp [v, c, t, enc, heq]
  have hsign (u : ℤˣ) (z : R) : u • z = z := by
    have hu : u = 1 ∨ u = -1 := by
      first | exact Int.units_eq_one_or u | exact?
    rcases hu with h | h
    · simp [h]
    · rw [h]
      change (-1 : ℤ) • z = z
      have hn : -z = z := by
        calc
          -z = -z + (z + z) := by rw [CharTwo.add_self_eq_zero, add_zero]
          _ = z := by abel
      simpa using hn
  calc
    _ = ∑ e : (i : I) → D i, ∏ j, ∑ u : Option I, w e j u := by
      apply Finset.sum_congr rfl
      intro e _
      apply Finset.prod_congr rfl
      intro j _
      simp [Fintype.sum_option, w, add_comm]
    _ = ∑ e : (i : I) → D i, ∑ φ : I → Option I, ∏ j, w e j (φ j) := by
      simp only [Fintype.prod_sum]
    _ = ∑ φ : I → Option I, ∑ e : (i : I) → D i, ∏ j, w e j (φ j) :=
      Finset.sum_comm
    _ = ∑ φ : I → Option I, v φ := by simp only [hval]
    _ = ∑ φ ∈ Finset.univ.image enc, v φ := by
      symm
      exact Finset.sum_subset (Finset.subset_univ _) fun φ _ hφ => hzero φ hφ
    _ = ∑ σ : Equiv.Perm I, ∏ i, ∑ x : D i, a (σ i) i x := by
      rw [Finset.sum_image (fun x _ y _ h => henc h)]
      exact Finset.sum_congr rfl fun σ _ => hperm σ
    _ = _ := by
      first
      | simpa only [Matrix.det_apply, Matrix.of_apply, hsign]
      | simpa only [Matrix.det_apply', Matrix.of_apply, hsign]
```
