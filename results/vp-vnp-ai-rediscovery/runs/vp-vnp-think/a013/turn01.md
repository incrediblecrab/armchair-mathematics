```lean
theorem boolean_sum_affine_product_eq_det
    {ι R : Type} [Fintype ι] [DecidableEq ι] [CommRing R] [CharP R 2]
    (A : Matrix ι ι R) (c : ι → R) :
    (∑ e : ι → Bool, ∏ i, (c i + ∑ j, if e j then A j i else 0)) = A.det := by
  classical
  let w (e : ι → Bool) (i : ι) : Option ι → R
    | none => c i
    | some j => if e j then A j i else 0
  let term (t : ι → Option ι) (e : ι → Bool) := ∏ i, w e i (t i)
  let emb (π : Equiv.Perm ι) : ι → Option ι := fun i => some (π i)
  let good := Finset.univ.image emb
  have hinj : Function.Injective emb := by
    intro π τ h
    apply Equiv.ext
    intro i
    exact Option.some.inj (congrFun h i)
  have expand (e : ι → Bool) :
      (∏ i, (c i + ∑ j, if e j then A j i else 0)) =
        ∑ t : ι → Option ι, term t e := by
    calc
      _ = ∏ i, ∑ o : Option ι, w e i o := by
        apply Finset.prod_congr rfl
        intro i _
        simp [Fintype.sum_option, w, add_comm]
      _ = _ := by
        change (∏ i, ∑ o : Option ι, w e i o) =
          ∑ t : ι → Option ι, ∏ i, w e i (t i)
        first
        | exact Fintype.prod_sum _
        | exact Fintype.prod_sum
        | simpa using
            (Finset.prod_univ_sum (fun _ : ι => (Finset.univ : Finset (Option ι))) (w e))
        | solve | simp [Finset.prod_univ_sum]
        | exact?
  have missed (t : ι → Option ι) (ht : t ∉ good) :
      ∃ j, ∀ i, t i ≠ some j := by
    by_contra! h
    choose u hu using h
    have hi : Function.Injective u := by
      intro i j hij
      exact Option.some.inj ((hu i).symm.trans ((congrArg t hij).trans (hu j)))
    let π : Equiv.Perm ι :=
      Equiv.ofBijective u ⟨hi, Finite.surjective_of_injective u hi⟩
    apply ht
    apply Finset.mem_image.mpr
    refine ⟨π.symm, Finset.mem_univ _, funext fun i => ?_⟩
    change some (π.symm i) = t i
    have hh := hu (π.symm i)
    change t (π (π.symm i)) = some (π.symm i) at hh
    simpa using hh.symm
  have cancel (t : ι → Option ι) (ht : t ∉ good) :
      (∑ e : ι → Bool, term t e) = 0 := by
    obtain ⟨j, hj⟩ := missed t ht
    let flip (e : ι → Bool) := Function.update e j (!e j)
    apply Finset.sum_ninvolution flip
    · intro e
      have hh : term t (flip e) = term t e := by
        apply Finset.prod_congr rfl
        intro i _
        cases hi : t i with
        | none => rfl
        | some k =>
          have hkj : k ≠ j := by
            rintro rfl
            exact hj i hi
          simp [w, flip, Function.update_of_ne hkj]
      rw [hh, CharTwo.add_self_eq_zero]
    · intro e _ h
      have hh := congrFun h j
      cases he : e j <;> simp [flip, he] at hh
    · simp
    · intro e
      funext k
      by_cases hk : k = j
      · subst k
        simp [flip]
      · simp [flip, Function.update_of_ne hk]
  have survive (π : Equiv.Perm ι) :
      (∑ e : ι → Bool, term (emb π) e) = ∏ i, A (π i) i := by
    calc
      _ = term (emb π) (fun _ => true) := by
        apply Finset.sum_eq_single (fun _ => true)
        · intro e _ he
          obtain ⟨j, hj⟩ : ∃ j, e j = false := by
            by_contra! h
            apply he
            funext j
            cases hh : e j <;> simp_all
          change (∏ i, w e i (emb π i)) = 0
          apply Finset.prod_eq_zero (Finset.mem_univ (π.symm j))
          simp [emb, w, hj]
        · simp
      _ = _ := by simp [term, emb, w]
  have sign_trivial (π : Equiv.Perm ι) (x : R) : Equiv.Perm.sign π • x = x := by
    have hn : -x = x := by
      calc
        -x = -x + (x + x) := by rw [CharTwo.add_self_eq_zero, add_zero]
        _ = x := by simp [← add_assoc]
    have hs : Equiv.Perm.sign π = 1 ∨ Equiv.Perm.sign π = -1 := by
      first | exact Int.units_eq_one_or _ | exact?
    rcases hs with hs | hs
    · simp [hs]
    · first | simpa [hs, Units.smul_def] using hn | simpa [hs] using hn
  calc
    _ = ∑ e : ι → Bool, ∑ t : ι → Option ι, term t e :=
      Finset.sum_congr rfl fun e _ => expand e
    _ = ∑ t : ι → Option ι, ∑ e : ι → Bool, term t e := Finset.sum_comm
    _ = ∑ t ∈ good, ∑ e : ι → Bool, term t e :=
      (Finset.sum_subset (Finset.subset_univ good) fun t _ ht => cancel t ht).symm
    _ = ∑ π : Equiv.Perm ι, ∏ i, A (π i) i := by
      dsimp only [good]
      rw [Finset.sum_image hinj.injOn]
      exact Finset.sum_congr rfl fun π _ => survive π
    _ = A.det := by
      first
      | rw [Matrix.det_apply]
        exact Finset.sum_congr rfl fun π _ => (sign_trivial π _).symm
      | rw [Matrix.det_apply']
        exact Finset.sum_congr rfl fun π _ => (sign_trivial π _).symm
```
