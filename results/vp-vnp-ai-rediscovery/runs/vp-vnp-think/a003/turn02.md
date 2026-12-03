```lean
theorem computes_boolSum_of_witness_multilinear
    {F V : Type} [Field F] [Fintype V] (h₂ : (2 : F) ≠ 0)
    {r s : ℕ} (p : MvPolynomial (V ⊕ Fin r) F) (hc : Computes p s)
    (hm : ∀ d ∈ p.support, ∀ i : Fin r, d (.inr i) ≤ 1) :
    Computes (∑ e : Fin r → Bool,
      aeval (Sum.elim (X : V → MvPolynomial V F) (fun i => if e i then 1 else 0)) p)
      (s + 2) := by
  classical
  let bit (b : Bool) : MvPolynomial V F := if b then 1 else 0
  let two : MvPolynomial V F := C (2 : F)
  let half : MvPolynomial V F := C ((2 : F)⁻¹)
  let ev (w : Fin r → MvPolynomial V F) :
      MvPolynomial (V ⊕ Fin r) F →ₐ[F] MvPolynomial V F :=
    aeval (Sum.elim (X : V → MvPolynomial V F) w)
  let mid := ev (fun _ => half)
  have hunit : two * half = 1 := by
    change C (2 : F) * C ((2 : F)⁻¹) = (1 : MvPolynomial V F)
    rw [← map_mul, mul_inv_cancel₀ h₂, map_one]
  have moment (j : ℕ) (hj : j ≤ 1) :
      (∑ b : Bool, bit b ^ j) = two * half ^ j := by
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
    · norm_num [bit, two, Fintype.sum_bool] <;>
        rw [show (2 : F) = 1 + 1 by norm_num, map_add, map_one] <;> norm_num
    · simp [bit, hunit]
  let base (d : (V ⊕ Fin r) →₀ ℕ) (c : F) : MvPolynomial V F :=
    C c * ∏ v : V, (X v : MvPolynomial V F) ^ d (.inl v)
  have eval_m (d : (V ⊕ Fin r) →₀ ℕ) (c : F) (w : Fin r → MvPolynomial V F) :
      ev w (monomial d c) = base d c * ∏ i, w i ^ d (.inr i) := by
    have full (z : V ⊕ Fin r → MvPolynomial V F) :
        d.prod (fun j k => z j ^ k) = ∏ j, z j ^ d j := by
      change (∏ j ∈ d.support, z j ^ d j) = ∏ j, z j ^ d j
      apply Finset.prod_subset (Finset.subset_univ _)
      intro j _ hj
      have hz : d j = 0 := by simpa only [Finsupp.mem_support_iff, not_not] using hj
      rw [hz, pow_zero]
    dsimp only [ev]
    rw [aeval_monomial, full, Fintype.prod_sum_type]
    exact (mul_assoc _ _ _).symm
  have distribute (k : ℕ) (u : Fin k → Bool → MvPolynomial V F) :
      (∑ e : Fin k → Bool, ∏ i, u i (e i)) = ∏ i, ∑ b : Bool, u i b := by
    first
    | exact (Fintype.prod_sum u).symm
    | symm
      simpa using (Finset.prod_univ_sum (fun _ : Fin k => (Finset.univ : Finset Bool)) u)
    | induction k with
      | zero => simp
      | succ k ih =>
        let q : (Bool × (Fin k → Bool)) ≃ (Fin (k + 1) → Bool) :=
          { toFun := fun t => Fin.cons t.1 t.2
            invFun := fun e => (e 0, fun i => e i.succ)
            left_inv := by rintro ⟨b, e⟩; rfl
            right_inv := by
              intro e
              funext i
              refine Fin.cases ?_ (fun j => ?_) i <;> rfl }
        calc
          _ = ∑ t : Bool × (Fin k → Bool), ∏ i, u i (Fin.cons t.1 t.2 i) :=
            (q.sum_comp (fun e => ∏ i, u i (e i))).symm
          _ = ∑ b : Bool, u 0 b * ∑ e : Fin k → Bool, ∏ i, u i.succ (e i) := by
            simp only [Fintype.sum_prod_type, Fin.prod_univ_succ, Fin.cons_zero,
              Fin.cons_succ, Finset.mul_sum]
          _ = _ := by
            rw [ih (fun i => u i.succ), ← Finset.sum_mul, Fin.prod_univ_succ]
  have sum_m (d : (V ⊕ Fin r) →₀ ℕ) (c : F) (hd : ∀ i : Fin r, d (.inr i) ≤ 1) :
      (∑ e : Fin r → Bool, ev (fun i => bit (e i)) (monomial d c)) =
        two ^ r * mid (monomial d c) := by
    calc
      _ = base d c * ∑ e : Fin r → Bool, ∏ i, bit (e i) ^ d (.inr i) := by
        simp only [eval_m, Finset.mul_sum]
      _ = base d c * ∏ i : Fin r, ∑ b : Bool, bit b ^ d (.inr i) :=
        congrArg (fun z => base d c * z) (distribute r (fun i b => bit b ^ d (.inr i)))
      _ = base d c * ∏ i : Fin r, (two * half ^ d (.inr i)) :=
        congrArg (fun z => base d c * z) (Finset.prod_congr rfl fun i _ => moment _ (hd i))
      _ = two ^ r * mid (monomial d c) := by
        simp only [mid, eval_m, Finset.prod_mul_distrib, Finset.prod_const,
          Finset.card_univ, Fintype.card_fin] <;> ac_rfl
  have expand (w : Fin r → MvPolynomial V F) :
      ev w p = ∑ d ∈ p.support, ev w (monomial d (p.coeff d)) := by
    rw [← map_sum]
    exact congrArg (ev w) p.as_sum
  have hsum : (∑ e : Fin r → Bool, ev (fun i => bit (e i)) p) = two ^ r * mid p := by
    calc
      _ = ∑ e : Fin r → Bool, ∑ d ∈ p.support,
          ev (fun i => bit (e i)) (monomial d (p.coeff d)) :=
        Finset.sum_congr rfl fun e _ => expand _
      _ = ∑ d ∈ p.support, ∑ e : Fin r → Bool,
          ev (fun i => bit (e i)) (monomial d (p.coeff d)) := Finset.sum_comm
      _ = ∑ d ∈ p.support, two ^ r * mid (monomial d (p.coeff d)) :=
        Finset.sum_congr rfl fun d hd => sum_m d _ (hm d hd)
      _ = _ := by
        rw [← Finset.mul_sum]
        exact congrArg (fun z => two ^ r * z) (expand (fun _ => half)).symm
  have hmid : Computes (mid p) s := by
    obtain ⟨l, hl, k, hk, hout⟩ := hc
    refine ⟨fun t => mid (l t), ?_, k, hk, congrArg mid hout⟩
    intro t ht
    rcases hl t ht with ⟨v, hv⟩ | ⟨a, ha⟩ | ⟨i, hi, j, hj, hadd⟩ | ⟨i, hi, j, hj, hmul⟩
    · rcases v with v | i
      · exact Or.inl ⟨v, by simp [hv, mid, ev]⟩
      · exact Or.inr (Or.inl ⟨(2 : F)⁻¹, by simp [hv, mid, ev, half]⟩)
    · exact Or.inr (Or.inl ⟨a, by simp [ha, mid, ev]⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨i, hi, j, hj, by simp [hadd]⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨i, hi, j, hj, by simp [hmul]⟩))
  change Computes (∑ e : Fin r → Bool, ev (fun i => bit (e i)) p) (s + 2)
  rw [hsum]
  obtain ⟨l, hl, k, hk, hout⟩ := hmid
  let L (t : ℕ) : MvPolynomial V F :=
    if t < s then l t else if t = s then two ^ r else two ^ r * mid p
  have old (t : ℕ) (ht : t < s) : L t = l t := by simp [L, ht]
  have atS : L s = two ^ r := by simp [L]
  have last : L (s + 1) = two ^ r * mid p := by simp [L]
  refine ⟨L, ?_, s + 1, by omega, last⟩
  intro t ht
  by_cases hlt : t < s
  · rw [old t hlt]
    rcases hl t hlt with hv | ha | ⟨i, hi, j, hj, h⟩ | ⟨i, hi, j, hj, h⟩
    · exact Or.inl hv
    · exact Or.inr (Or.inl ha)
    · exact Or.inr (Or.inr (Or.inl ⟨i, hi, j, hj, by
        simpa only [old i (hi.trans hlt), old j (hj.trans hlt)] using h⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨i, hi, j, hj, by
        simpa only [old i (hi.trans hlt), old j (hj.trans hlt)] using h⟩))
  · by_cases he : t = s
    · subst t
      exact Or.inr (Or.inl ⟨(2 : F) ^ r, by rw [atS, map_pow]⟩)
    · have he' : t = s + 1 := by omega
      subst t
      exact Or.inr (Or.inr (Or.inr ⟨s, by omega, k, by omega, by
        rw [last, atS, old k hk, hout]⟩))
```
