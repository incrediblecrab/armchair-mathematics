```lean
private theorem append_affine_factor {F V : Type} [CommSemiring F]
    {p : MvPolynomial V F} {s : ℕ} (hp : Computes p s) (v : V) (a b : F) :
    Computes (p * (C a * X v + C b)) (s + 6) := by
  obtain ⟨l, hl, k, hk, hout⟩ := hp
  let tail : ℕ → MvPolynomial V F
    | 0 => X v
    | 1 => C a
    | 2 => C b
    | 3 => C a * X v
    | 4 => C a * X v + C b
    | _ => p * (C a * X v + C b)
  let L (i : ℕ) := if i < s then l i else tail (i - s)
  have old {i : ℕ} (hi : i < s) : L i = l i := by simp [L, hi]
  have fresh (j : ℕ) : L (s + j) = tail j := by
    have hj : ¬ s + j < s := by omega
    simp [L, hj]
  have hzero : L s = tail 0 := fresh 0
  refine ⟨L, ?_, s + 5, by omega, fresh 5⟩
  intro i hi
  by_cases his : i < s
  · rcases hl i his with ⟨z, hz⟩ | ⟨c, hc⟩ | ⟨u, hu, w, hw, he⟩ | ⟨u, hu, w, hw, he⟩
    · exact Or.inl ⟨z, (old his).trans hz⟩
    · exact Or.inr (Or.inl ⟨c, (old his).trans hc⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨u, hu, w, hw, by
        simpa only [old his, old (lt_trans hu his), old (lt_trans hw his)] using he⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨u, hu, w, hw, by
        simpa only [old his, old (lt_trans hu his), old (lt_trans hw his)] using he⟩))
  · have cases_i : i = s ∨ i = s+1 ∨ i = s+2 ∨ i = s+3 ∨ i = s+4 ∨ i = s+5 := by omega
    rcases cases_i with h | h | h | h | h | h <;> subst i
    · exact Or.inl ⟨v, hzero⟩
    · exact Or.inr (Or.inl ⟨a, fresh 1⟩)
    · exact Or.inr (Or.inl ⟨b, fresh 2⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨s+1, by omega, s, by omega, by
        rw [fresh 3, fresh 1, hzero]⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨s+3, by omega, s+2, by omega, by
        rw [fresh 4, fresh 3, fresh 2]⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨k, by omega, s+4, by omega, by
        rw [fresh 5, old hk, hout, fresh 4]⟩))

/-- Even on linear-size, degree-at-most-`r` factors, computing the Boolean
sum of a product by separated terms requires at least `2^r` terms.
Neither summary function is assumed linear. -/
theorem boolean_product_sum_separation_rank {F : Type} [Field F] (r k : ℕ)
    (u v : Fin k → MvPolynomial (Fin r) F → F)
    (h : ∀ p q : MvPolynomial (Fin r) F,
      Computes p (1 + 6*r) → p.totalDegree ≤ r →
      Computes q (1 + 6*r) → q.totalDegree ≤ r →
      (∑ e : Fin r → Bool,
        MvPolynomial.eval (fun i => if e i then 1 else 0) (p * q)) =
        ∑ j : Fin k, u j p * v j q) :
    2 ^ r ≤ k := by
  classical
  let fac (b : Bool) (i : Fin r) : MvPolynomial (Fin r) F :=
    C (if b then (1 : F) else -1) * X i + C (if b then (0 : F) else 1)
  have dmul (p q : MvPolynomial (Fin r) F) :
      (p * q).totalDegree ≤ p.totalDegree + q.totalDegree := by
    first | exact MvPolynomial.totalDegree_mul _ _ | exact?
  have dadd (p q : MvPolynomial (Fin r) F) :
      (p + q).totalDegree ≤ max p.totalDegree q.totalDegree := by
    first | exact MvPolynomial.totalDegree_add _ _ | exact?
  have dfac (b : Bool) (i : Fin r) : (fac b i).totalDegree ≤ 1 := by
    dsimp only [fac]
    refine (dadd _ _).trans (max_le ?_ ?_)
    · exact (dmul _ _).trans (by simp)
    · simp
  have build (e : Fin r → Bool) (t : Finset (Fin r)) :
      Computes (∏ i ∈ t, fac (e i) i) (1 + 6*t.card) ∧
        (∏ i ∈ t, fac (e i) i).totalDegree ≤ t.card := by
    induction t using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty, Finset.card_empty, Nat.mul_zero, Nat.add_zero]
      refine ⟨?_, by simp⟩
      exact ⟨fun _ => 1, fun _ _ => Or.inr (Or.inl ⟨1, by simp⟩), 0, by decide, rfl⟩
    | @insert i t hi ih =>
      obtain ⟨hc, hd⟩ := ih
      rw [Finset.prod_insert hi]
      constructor
      · have hs : 1 + 6*(insert i t).card = 1 + 6*t.card + 6 := by
          simp [hi, Nat.mul_add, Nat.mul_succ, Nat.add_assoc]
        rw [hs, mul_comm (fac (e i) i) (∏ j ∈ t, fac (e j) j)]
        exact append_affine_factor hc i (if e i then 1 else -1) (if e i then 0 else 1)
      · have H := (dmul (fac (e i) i) (∏ j ∈ t, fac (e j) j)).trans
            (Nat.add_le_add (dfac (e i) i) hd)
        simpa [hi, Nat.add_comm] using H
  let D (e : Fin r → Bool) : MvPolynomial (Fin r) F := ∏ i, fac (e i) i
  have small (e : Fin r → Bool) :
      Computes (D e) (1 + 6*r) ∧ (D e).totalDegree ≤ r := by
    simpa [D] using build e Finset.univ
  let x (e : Fin r → Bool) (i : Fin r) : F := if e i then 1 else 0
  have efac (e : Fin r → Bool) (b : Bool) (i : Fin r) :
      MvPolynomial.eval (x e) (fac b i) = if e i = b then 1 else 0 := by
    cases hb : e i <;> cases b <;> simp [fac, x, hb]
  have ed (t a : Fin r → Bool) :
      MvPolynomial.eval (x t) (D a) = if t = a then 1 else 0 := by
    simp only [D, map_prod, efac]
    by_cases hta : t = a
    · subst a
      simp
    · rw [if_neg hta]
      obtain ⟨i, hi⟩ : ∃ i, t i ≠ a i := by
        by_contra! hh
        exact hta (funext hh)
      exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
  have orth (a b : Fin r → Bool) :
      (∑ t : Fin r → Bool, MvPolynomial.eval (x t) (D a * D b)) =
        if a = b then 1 else 0 := by
    simp only [map_mul, ed]
    rw [Finset.sum_eq_single a]
    · simp
    · intro t _ ht
      simp [ht]
    · simp
  let A : Matrix (Fin r → Bool) (Fin k) F := fun a j => u j (D a)
  let B : Matrix (Fin k) (Fin r → Bool) F := fun j b => v j (D b)
  have hAB : A * B = 1 := by
    apply Matrix.ext
    intro a b
    have hab := h (D a) (D b) (small a).1 (small a).2 (small b).1 (small b).2
    simpa only [Matrix.mul_apply, Matrix.one_apply, A, B] using
      hab.symm.trans (orth a b)
  calc
    2 ^ r = (1 : Matrix (Fin r → Bool) (Fin r → Bool) F).rank := by simp
    _ = (A * B).rank := by rw [hAB]
    _ ≤ A.rank := by
      first | exact Matrix.rank_mul_le_left _ _ | exact Matrix.rank_mul_le_right _ _ | exact?
    _ ≤ Fintype.card (Fin k) := by
      first | exact Matrix.rank_le_card_width A | exact?
    _ = k := Fintype.card_fin _
```
