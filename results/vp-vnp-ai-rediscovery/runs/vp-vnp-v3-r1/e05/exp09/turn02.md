```lean
open Classical in
theorem tri_bit_filter {r : ℕ} {R : Type*} [CommRing R] [CharP R 2]
    (f : Fin r → Fin r) (c : Fin r → R) :
    (∑ e : Fin r → Bool, ∏ i, if e (f i) then c i else 0) =
      if Function.Surjective f then ∏ i, c i else 0 := by
  classical
  let w (e : Fin r → Bool) : R := ∏ i, if e (f i) then c i else 0
  change (∑ e, w e) = _
  by_cases hs : Function.Surjective f
  · rw [if_pos hs]
    calc
      _ = w (fun _ => true) := by
        apply Finset.sum_eq_single (fun _ => true)
        · intro e _ he
          obtain ⟨j, hj⟩ : ∃ j, e j ≠ true :=
            Classical.not_forall.mp (fun h => he (funext h))
          obtain ⟨i, hi⟩ := hs j
          unfold w
          apply Finset.prod_eq_zero (Finset.mem_univ i)
          simp [hi, hj]
        · simp
      _ = _ := by simp [w]
  · rw [if_neg hs]
    obtain ⟨j, hj⟩ : ∃ j, ¬ ∃ i, f i = j := Classical.not_forall.mp hs
    let flip (e : Fin r → Bool) := Function.update e j (!e j)
    apply Finset.sum_ninvolution flip
    · intro e
      have hw : w (flip e) = w e := by
        unfold w
        apply Finset.prod_congr rfl
        intro i _
        have hij : f i ≠ j := fun h => hj ⟨i, h⟩
        simp [flip, Function.update_of_ne hij]
      rw [hw, CharTwo.add_self_eq_zero]
    · intro e _ he
      have h := congrFun he j
      cases hb : e j <;> simp [flip, hb] at h
    · simp
    · intro e
      funext i
      by_cases hi : i = j
      · subst i
        simp [flip]
      · simp [flip, Function.update_of_ne hi]

open Classical in
theorem tri_sum_linear_forms {r : ℕ} {R : Type*} [CommRing R] [CharP R 2]
    (A : Matrix (Fin r) (Fin r) R) :
    (∑ e : Fin r → Bool, ∏ i, ∑ j, if e j then A i j else 0) =
      ∑ f : Fin r → Fin r, if Function.Surjective f then ∏ i, A i (f i) else 0 := by
  classical
  calc
    _ = ∑ e : Fin r → Bool, ∑ f : Fin r → Fin r,
          ∏ i, if e (f i) then A i (f i) else 0 := by
      apply Finset.sum_congr rfl
      intro e _
      rw [Finset.prod_univ_sum]
      have h : Fintype.piFinset (fun _ : Fin r => (Finset.univ : Finset (Fin r))) =
          Finset.univ := by ext f; simp
      rw [h]
    _ = ∑ f : Fin r → Fin r, ∑ e : Fin r → Bool,
          ∏ i, if e (f i) then A i (f i) else 0 := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun f _ => tri_bit_filter f (fun i => A i (f i))

theorem tri_det_perm {r : ℕ} {R : Type*} [CommRing R] [CharP R 2]
    (A : Matrix (Fin r) (Fin r) R) :
    A.det = ∑ σ : Equiv.Perm (Fin r), ∏ i, A i (σ i) := by
  classical
  rw [← Matrix.det_transpose A, Matrix.det_apply']
  apply Finset.sum_congr rfl
  intro σ _
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;>
    simp [h, Matrix.transpose_apply, CharTwo.neg_eq]

theorem tri_boolean_det {r : ℕ} {R : Type*} [CommRing R] [CharP R 2]
    (A : Matrix (Fin r) (Fin r) R) :
    (∑ e : Fin r → Bool, ∏ i, ∑ j, if e j then A i j else 0) = A.det := by
  classical
  rw [tri_sum_linear_forms, ← Finset.sum_filter, tri_det_perm]
  symm
  apply Finset.sum_bij (fun (σ : Equiv.Perm (Fin r)) _ => (σ : Fin r → Fin r))
  · intro σ _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, σ.surjective⟩
  · intro σ _ τ _ h
    exact Equiv.ext (congrFun h)
  · intro f hf
    have hs := (Finset.mem_filter.mp hf).2
    have hi : Function.Injective f := Finite.injective_iff_surjective.mpr hs
    exact ⟨Equiv.ofBijective f ⟨hi, hs⟩, Finset.mem_univ _, rfl⟩
  · intro σ _
    rfl

#check List.ofFn_succ'
#check List.ofFn_succ
#check List.prod_append
#check Matrix.mul_apply
#check Fin.sum_univ_castSucc
#check Fin.castSucc_lt_last
#check Fin.castSucc_lt_castSucc_iff
#check Fin.castSucc_inj
#check Fin.last_ne_castSucc
#check Matrix.cons_val_zero
#check Matrix.cons_val_one
```
