```lean
/-- A fixed weighted sum of evaluations needs at least `2^r` nodes to implement
Boolean summation, even if it only has to work on linear-size, degree-`2*r`
circuits. The nodes need not be Boolean. -/
theorem boolean_sum_fixed_eval_lower_bound {F : Type} [Field F] {r m : ℕ}
    (z : Fin m → Fin r → F) (w : Fin m → F)
    (rule : ∀ p : MvPolynomial (Fin r) F, Computes p (7 * r + 1) →
      p.totalDegree ≤ 2 * r →
      (∑ k, w k * MvPolynomial.eval (z k) p) =
        ∑ e : Fin r → Bool,
          MvPolynomial.eval (fun i => if e i then (1 : F) else 0) p) :
    2 ^ r ≤ m := by
  classical
  let fac (i : Fin r) (b : Bool) : MvPolynomial (Fin r) F :=
    if b then X i else 1 + X i * C (-1 : F)
  have appendPair (p : MvPolynomial (Fin r) F) (s : ℕ) (i : Fin r)
      (a b : Bool) (hs : Computes p s) :
      Computes (p * (fac i a * fac i b)) (s + 7) := by
    obtain ⟨l, hl, u, hu, hout⟩ := hs
    let block : ℕ → MvPolynomial (Fin r) F
      | 0 => X i
      | 1 => C (-1)
      | 2 => X i * C (-1)
      | 3 => 1
      | 4 => fac i false
      | 5 => fac i a * fac i b
      | _ => p * (fac i a * fac i b)
    let l' (k : ℕ) := if k < s then l k else block (k - s)
    have old {k : ℕ} (hk : k < s) : l' k = l k := if_pos hk
    have newGate (j : ℕ) : l' (s + j) = block j := by
      have hn : ¬ s + j < s := by omega
      simp [l', hn]
    let pos (c : Bool) := if c then s else s + 4
    have hpos (c : Bool) : l' (pos c) = fac i c := by
      cases c
      · exact newGate 4
      · exact newGate 0
    have hlt (c : Bool) : pos c < s + 5 := by
      cases c <;> simp [pos] <;> omega
    refine ⟨l', ?_, s + 6, by omega, newGate 6⟩
    intro k hk
    by_cases h : k < s
    · rcases hl k h with ⟨j, hj⟩ | ⟨c, hc⟩ | ⟨v, hv, t, ht, he⟩ | ⟨v, hv, t, ht, he⟩
      · exact Or.inl ⟨j, (old h).trans hj⟩
      · exact Or.inr (Or.inl ⟨c, (old h).trans hc⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨v, hv, t, ht, by
          simpa only [old h, old (hv.trans h), old (ht.trans h)] using he⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨v, hv, t, ht, by
          simpa only [old h, old (hv.trans h), old (ht.trans h)] using he⟩))
    · have hk' : k = s ∨ k = s + 1 ∨ k = s + 2 ∨ k = s + 3 ∨
          k = s + 4 ∨ k = s + 5 ∨ k = s + 6 := by omega
      rcases hk' with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inl ⟨i, newGate 0⟩
      · exact Or.inr (Or.inl ⟨-1, newGate 1⟩)
      · refine Or.inr (Or.inr (Or.inr ⟨s, by omega, s + 1, by omega, ?_⟩))
        change l' (s + 2) = l' (s + 0) * l' (s + 1)
        rw [newGate 2, newGate 0, newGate 1]
      · exact Or.inr (Or.inl ⟨1, by simpa [block] using newGate 3⟩)
      · refine Or.inr (Or.inr (Or.inl ⟨s + 3, by omega, s + 2, by omega, ?_⟩))
        rw [newGate 4, newGate 3, newGate 2]
      · refine Or.inr (Or.inr (Or.inr ⟨pos a, hlt a, pos b, hlt b, ?_⟩))
        rw [newGate 5, hpos a, hpos b]
      · refine Or.inr (Or.inr (Or.inr ⟨u, by omega, s + 5, by omega, ?_⟩))
        rw [newGate 6, old hu, hout, newGate 5]
  have degFac (i : Fin r) (b : Bool) : (fac i b).totalDegree ≤ 1 := by
    cases b
    · change (1 + X i * C (-1 : F) : MvPolynomial (Fin r) F).totalDegree ≤ 1
      apply (MvPolynomial.totalDegree_add _ _).trans
      apply max_le
      · simp
      · exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)
    · simp [fac]
  let test (a b : Fin r → Bool) (t : Finset (Fin r)) :=
    ∏ i ∈ t, fac i (a i) * fac i (b i)
  have testBudget (a b : Fin r → Bool) (t : Finset (Fin r)) :
      Computes (test a b t) (7 * t.card + 1) ∧
        (test a b t).totalDegree ≤ 2 * t.card := by
    induction t using Finset.induction_on with
    | empty =>
      constructor
      · have hc : Computes (1 : MvPolynomial (Fin r) F) 1 :=
          ⟨fun _ => 1, fun _ _ => Or.inr (Or.inl ⟨1, by simp⟩), 0, by decide, rfl⟩
        simpa [test] using hc
      · simp [test]
    | @insert i t hi ih =>
      obtain ⟨hs, hd⟩ := ih
      have hp : test a b (insert i t) =
          test a b t * (fac i (a i) * fac i (b i)) := by
        simp [test, hi, mul_comm]
      have hcard : (insert i t).card = t.card + 1 := by simp [hi]
      rw [hp, hcard]
      constructor
      · rw [show 7 * (t.card + 1) + 1 = (7 * t.card + 1) + 7 by omega]
        exact appendPair _ _ i _ _ hs
      · have h₁ := MvPolynomial.totalDegree_mul (test a b t) (fac i (a i) * fac i (b i))
        have h₂ := MvPolynomial.totalDegree_mul (fac i (a i)) (fac i (b i))
        have h₃ := degFac i (a i)
        have h₄ := degFac i (b i)
        omega
  let point (e : Fin r → Bool) (i : Fin r) : F := if e i then 1 else 0
  let atom (a : Fin r → Bool) := ∏ i, fac i (a i)
  have evalAtom (a e : Fin r → Bool) :
      MvPolynomial.eval (point e) (atom a) = if a = e then 1 else 0 := by
    have hf (i : Fin r) : MvPolynomial.eval (point e) (fac i (a i)) =
        if a i = e i then 1 else 0 := by
      cases ha : a i <;> cases he : e i <;> simp [point, fac, ha, he]
    simp only [atom, map_prod, hf]
    by_cases h : a = e
    · simp [h]
    · rw [if_neg h]
      obtain ⟨i, hi⟩ : ∃ i, a i ≠ e i := by
        by_contra! hall
        exact h (funext hall)
      exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
  let v (a : Fin r → Bool) (k : Fin m) := MvPolynomial.eval (z k) (atom a)
  have gram (a b : Fin r → Bool) :
      ∑ k, v a k * (w k * v b k) = if a = b then 1 else 0 := by
    obtain ⟨hs, hd⟩ := testBudget a b Finset.univ
    have hp : test a b Finset.univ = atom a * atom b := by
      simp only [test, atom, Finset.prod_mul_distrib]
    calc
      _ = ∑ k, w k * MvPolynomial.eval (z k) (test a b Finset.univ) := by
        apply Finset.sum_congr rfl
        intro k _
        simp only [v, hp, map_mul]
        ring
      _ = ∑ e : Fin r → Bool, MvPolynomial.eval (point e) (test a b Finset.univ) :=
        rule _ (by simpa using hs) (by simpa using hd)
      _ = if a = b then 1 else 0 := by
        simp only [hp, map_mul, evalAtom]
        rw [Finset.sum_eq_single a]
        · by_cases h : a = b
          · simp [h]
          · simp [h, Ne.symm h]
        · intro e _ he
          simp [Ne.symm he]
        · simp
  have li : LinearIndependent F v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hz (b : Fin r → Bool) : c b = 0 := by
      have hk (k : Fin m) : ∑ a, c a * v a k = 0 := by
        simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
          using congrFun hc k
      calc
        c b = ∑ a : Fin r → Bool, c a * (if a = b then 1 else 0) := by simp [mul_ite]
        _ = ∑ a, c a * (∑ k, v a k * (w k * v b k)) := by simp_rw [gram]
        _ = ∑ k, (∑ a, c a * v a k) * (w k * v b k) := by
          simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
          rw [Finset.sum_comm]
        _ = 0 := by simp [hk]
    first | exact hz | exact funext hz
  have hh : Fintype.card (Fin r → Bool) ≤ Module.finrank F (Fin m → F) := by
    first | exact li.fintype_card_le_finrank | exact?
  first | simpa using hh | simpa [Module.finrank_pi] using hh
```
