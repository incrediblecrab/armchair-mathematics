```lean
open scoped Classical

def walkBit {R : Type} [CommRing R] (b : Bool) : R := if b then 1 else 0

theorem walk_signed_filter {R I K : Type} [CommRing R] [Fintype I] [Fintype K]
    (v : K → I) :
    (∑ e : I → Bool, (∏ i, ((2 : R) * walkBit (e i) - 1)) *
      (∏ k, (walkBit (e (v k)) : R))) =
      if Function.Surjective v then 1 else 0 := by
  classical
  let s (b : Bool) : R := 2 * walkBit b - 1
  change (∑ e : I → Bool, (∏ i, s (e i)) * (∏ k, (walkBit (e (v k)) : R))) = _
  by_cases hv : Function.Surjective v
  · rw [if_pos hv, Finset.sum_eq_single (fun _ => true)]
    · norm_num [s, walkBit]
    · intro e _ he
      by_cases hall : ∀ i, e i = true
      · exact (he (funext hall)).elim
      · obtain ⟨i, hi⟩ : ∃ i, e i ≠ true := by simpa [not_forall] using hall
        obtain ⟨k, hk⟩ := hv i
        apply mul_eq_zero_of_right
        apply Finset.prod_eq_zero (Finset.mem_univ k)
        cases hb : e i <;> simp_all [walkBit]
    · simp
  · rw [if_neg hv]
    obtain ⟨i, hi⟩ : ∃ i, ∀ k, v k ≠ i := by
      by_contra! h
      exact hv h
    let flip (e : I → Bool) := Function.update e i (!e i)
    have split (e : I → Bool) : (∏ j, s (e j)) =
        s (e i) * ∏ j ∈ Finset.univ.erase i, s (e j) :=
      (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
    apply Finset.sum_ninvolution flip
    · intro e
      have hm : (∏ k, (walkBit (flip e (v k)) : R)) =
          ∏ k, (walkBit (e (v k)) : R) := by
        apply Finset.prod_congr rfl
        intro k _
        simp [flip, Function.update_of_ne (hi k)]
      have hw : (∏ j, s (flip e j)) = -(∏ j, s (e j)) := by
        rw [split (flip e), split e]
        have hr : (∏ j ∈ Finset.univ.erase i, s (flip e j)) =
            ∏ j ∈ Finset.univ.erase i, s (e j) := by
          apply Finset.prod_congr rfl
          intro j hj
          simp [flip, Function.update_of_ne (Finset.mem_erase.mp hj).1]
        have hn : s (flip e i) = -s (e i) := by
          cases hb : e i <;> simp [flip, s, walkBit, hb] <;> ring
        rw [hr, hn, neg_mul]
      rw [hw, hm]
      ring
    · intro e _ he
      have h := congrFun he i
      cases hb : e i <;> simp [flip, hb] at h
    · simp
    · intro e
      funext j
      by_cases hj : j = i
      · subst j
        simp [flip]
      · simp [flip, Function.update_of_ne hj]

noncomputable def walkDP {A I : Type} [CommSemiring A] [Fintype I]
    (x : I → I → A) (y : I → A) : ℕ → I → A
  | 0, j => y j
  | t+1, j => y j * ∑ i, walkDP x y t i * x i j

def walkEdges {A I : Type} [CommSemiring A] (x : I → I → A) :
    (t : ℕ) → I → (Fin t → I) → A
  | 0, _, _ => 1
  | t+1, j, u => walkEdges x t (u 0) (fun k => u k.succ) * x (u 0) j

theorem walk_uncons_sum {I A : Type} [Fintype I] [AddCommMonoid A]
    {t : ℕ} (f : (Fin (t+1) → I) → A) :
    ∑ u, f u = ∑ j : I, ∑ u : Fin t → I, f (Fin.cons j u) := by
  rw [← (Fin.consEquiv (fun _ : Fin (t+1) => I)).sum_comp f, Fintype.sum_prod_type] <;> rfl

theorem walkDP_expand {A I : Type} [CommSemiring A] [Fintype I]
    (x : I → I → A) (y : I → A) (t : ℕ) (j : I) :
    walkDP x y t j = ∑ u : Fin t → I, walkEdges x t j u * (y j * ∏ k, y (u k)) := by
  induction t generalizing j with
  | zero => simp [walkDP, walkEdges]
  | succ t ih =>
    rw [walkDP, walk_uncons_sum]
    simp only [walkEdges, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    simp_rw [ih]
    simp only [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro u _
    ring

theorem walk_total_expand {A I : Type} [CommSemiring A] [Fintype I]
    (x : I → I → A) (y : I → A) (t : ℕ) :
    (∑ j, walkDP x y t j) = ∑ v : Fin (t+1) → I,
      walkEdges x t (v 0) (fun k => v k.succ) * ∏ k, y (v k) := by
  rw [walk_uncons_sum]
  simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, walkDP_expand]

theorem walk_weighted {A I : Type} [CommRing A] [Fintype I]
    (x : I → I → A) (t : ℕ) :
    (∑ e : I → Bool, (∏ i, ((2 : A) * walkBit (e i) - 1)) *
      ∑ j, walkDP x (fun i => walkBit (e i)) t j) =
    ∑ v : Fin (t+1) → I, if Function.Surjective v then
      walkEdges x t (v 0) (fun k => v k.succ) else 0 := by
  simp_rw [walk_total_expand, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  let a := walkEdges x t (v 0) (fun k => v k.succ)
  calc
    _ = ∑ e : I → Bool, ((∏ i, ((2 : A) * walkBit (e i) - 1)) *
          ∏ k, walkBit (e (v k))) * a := by
      apply Finset.sum_congr rfl
      intro e _
      dsimp [a]
      ring
    _ = _ := by
      rw [← Finset.sum_mul, walk_signed_filter]
      split <;> simp [a]

#check Finsupp.single_apply
#check Finset.sum_apply
#check Finsupp.single_eq_same
#check Finsupp.coe_finset_sum
#check MvPolynomial.C_mul_monomial
#check MvPolynomial.X
#check MvPolynomial.coeff_sum
#check MvPolynomial.coeff_add
#check MvPolynomial.coeff_C_mul
#check Equiv.ofBijective_apply
```
