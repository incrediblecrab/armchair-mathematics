```lean
#check_failure W
#check_failure W_F
#check_failure wf_notP_iff_profile
#check Fin.consEquiv
#check Equiv.sum_comp
#check Fintype.sum_prod_type
#check Fintype.sum_bool
#check Fin.sum_univ_succ
#check Submodule.finrank_sup_add_finrank_inf_eq
#check LinearMap.finrank_map_eq_of_injective
#check LinearMap.mulLeft
#check MvPolynomial.finrank_restrictTotalDegree
#check_failure computes_rename_nonexistent

-- The two scan registers, processing the head after the tail.
def lbScan {A : Type} [CommRing A] :
    (n : ℕ) → (Fin n → A) → (Fin n → A) → A × A
  | 0, _, _ => (1, 0)
  | n + 1, b, y =>
    let t := lbScan n (fun i => b i.succ) (fun i => y i.succ)
    (t.1 * (1 - b 0), t.2 * (1 - b 0) + t.1 * y 0 * b 0)

def lbBit {A : Type} [CommRing A] (e : Bool) : A := if e then 1 else 0

theorem lbScan_fst {A : Type} [CommRing A] (n : ℕ) (e : Fin n → Bool)
    (y : Fin n → A) :
    (lbScan n (fun i => lbBit (e i)) y).1 =
      if (∀ i, e i = false) then 1 else 0 := by
  classical
  induction n with
  | zero => simp [lbScan]
  | succ n ih =>
    rw [Fin.forall_fin_succ]
    cases h : e 0 <;> simp [lbScan, ih, lbBit, h]

def lbDot {A : Type} [CommRing A] {n : ℕ} (e : Fin n → Bool) (x : Fin n → A) : A :=
  ∑ i, lbBit (e i) * x i

theorem lbScan_sum {A : Type} [CommRing A] (n d : ℕ) (x y : Fin n → A) :
    (∑ e : Fin n → Bool, (lbDot e x)^d *
      (lbScan n (fun i => lbBit (e i)) y).2) = ∑ i, (x i)^d * y i := by
  classical
  induction n with
  | zero => simp [lbScan]
  | succ n ih =>
    let T := fun (e : Fin (n+1) → Bool) =>
      (lbDot e x)^d * (lbScan (n+1) (fun i => lbBit (e i)) y).2
    change (∑ e, T e) = _
    let c : Bool × (Fin n → Bool) ≃ (Fin (n+1) → Bool) := Fin.consEquiv _
    rw [← c.sum_comp T, Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_succ]
    have hf (e : Fin n → Bool) :
        T (c (false, e)) = (lbDot e (fun i => x i.succ))^d *
          (lbScan n (fun i => lbBit (e i)) (fun i => y i.succ)).2 := by
      simp [T, c, lbDot, Fin.sum_univ_succ, lbScan, lbBit]
    have ht (e : Fin n → Bool) :
        T (c (true, e)) = if (∀ i, e i = false) then (x 0)^d * y 0 else 0 := by
      simp only [T, c, lbDot, Fin.sum_univ_succ, lbScan, Fin.consEquiv_apply,
        Fin.cons_zero, Fin.cons_succ]
      rw [lbScan_fst]
      by_cases he : ∀ i, e i = false <;> simp [he, lbBit]
    simp_rw [ht, hf]
    have uniq : (∑ e : Fin n → Bool, if (∀ i, e i = false) then (x 0)^d * y 0 else 0)
        = (x 0)^d * y 0 := by
      apply Finset.sum_eq_single_of_mem (fun _ => false) (Finset.mem_univ _) |>.trans
      · simp
      · intro e _ he
        exact if_neg (fun h => he (funext h))
    rw [uniq, ih]
```
