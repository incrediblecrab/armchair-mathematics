```lean
theorem symbolic_decoder_yields_fixed_rule {F : Type} [Field F] {r m s d : ℕ}
    (z : Fin m → Fin r → Polynomial F)
    (D : MvPolynomial (Fin m) (Polynomial F))
    (rule : ∀ q : MvPolynomial (Unit ⊕ Fin r) F, Computes q (s + 2) →
      q.totalDegree ≤ d + 1 →
      MvPolynomial.eval (fun k => aeval
        (Sum.elim (fun _ : Unit => (Polynomial.X : Polynomial F)) (z k)) q) D =
        ∑ e : Fin r → Bool, aeval
          (Sum.elim (fun _ : Unit => (Polynomial.X : Polynomial F))
            (fun i => Polynomial.C (if e i then (1 : F) else 0))) q) :
    ∃ w : Fin m → F, ∀ p : MvPolynomial (Fin r) F, Computes p s →
      p.totalDegree ≤ d →
      (∑ k, w k * MvPolynomial.eval (fun i => (z k i).coeff 0) p) =
        ∑ e : Fin r → Bool,
          MvPolynomial.eval (fun i => if e i then (1 : F) else 0) p := by
  classical
  have mul0 (u v : Polynomial F) :
      (u * v).coeff 0 = u.coeff 0 * v.coeff 0 := by
    first | exact Polynomial.mul_coeff_zero u v | simp [Polynomial.coeff_mul]
  have tail0 (u : Polynomial F) : (u * Polynomial.X).coeff 0 = 0 := by
    simp [mul0]
  have tail1 (u : Polynomial F) : (u * Polynomial.X).coeff 1 = u.coeff 0 := by
    first | exact Polynomial.coeff_mul_X u 0 | simp [Polynomial.coeff_mul]

  have jet (Q : MvPolynomial (Fin m) (Polynomial F)) :
      ∃ a b : F, ∃ w : Fin m → F, ∀ v : Fin m → Polynomial F,
        (MvPolynomial.eval (fun i => v i * Polynomial.X) Q).coeff 0 = a ∧
        (MvPolynomial.eval (fun i => v i * Polynomial.X) Q).coeff 1 =
          b + ∑ i, w i * (v i).coeff 0 := by
    induction Q using MvPolynomial.induction_on with
    | C c =>
      exact ⟨c.coeff 0, c.coeff 1, fun _ => 0, fun v => by simp⟩
    | add Q R hQ hR =>
      obtain ⟨a, b, w, hw⟩ := hQ
      obtain ⟨c, t, u, hu⟩ := hR
      refine ⟨a + c, b + t, fun i => w i + u i, fun v => ?_⟩
      constructor
      · simp only [map_add, Polynomial.coeff_add, (hw v).1, (hu v).1]
      · simp only [map_add, Polynomial.coeff_add, (hw v).2, (hu v).2,
          add_mul, Finset.sum_add_distrib]
        abel
    | mul_X Q i hQ =>
      obtain ⟨a, b, w, hw⟩ := hQ
      refine ⟨0, 0, fun j => if j = i then a else 0, fun v => ?_⟩
      simp only [map_mul, MvPolynomial.eval_X, ← mul_assoc, tail0, tail1,
        mul0, (hw v).1] <;> simp [ite_mul]

  obtain ⟨a, b, w, hw⟩ := jet D
  have zeroCircuit : Computes (0 : MvPolynomial (Unit ⊕ Fin r) F) (s + 2) :=
    ⟨fun _ => 0, fun _ _ => Or.inr (Or.inl ⟨0, by simp⟩), 0, by omega, rfl⟩
  have zeroDecode : MvPolynomial.eval (fun _ : Fin m => (0 : Polynomial F)) D = 0 := by
    simpa using rule 0 zeroCircuit (by simp)
  have hb : b = 0 := by
    have h := (hw (fun _ => 0)).2
    simp only [zero_mul, zeroDecode] at h
    simpa using h.symm

  let sub (v : Fin r → Polynomial F) : Unit ⊕ Fin r → Polynomial F :=
    Sum.elim (fun _ => Polynomial.X) v
  have renamed (v : Fin r → Polynomial F) (p : MvPolynomial (Fin r) F) :
      aeval (sub v) (rename (Sum.inr : Fin r → Unit ⊕ Fin r) p) = aeval v p := by
    induction p using MvPolynomial.induction_on <;> simp_all [sub]
  have scalar (v : Fin r → Polynomial F) (p : MvPolynomial (Fin r) F) :
      (aeval v p).coeff 0 = MvPolynomial.eval (fun i => (v i).coeff 0) p := by
    induction p using MvPolynomial.induction_on <;>
      simp_all [Polynomial.algebraMap_eq]

  refine ⟨w, ?_⟩
  intro p hs hd
  let u := rename (Sum.inr : Fin r → Unit ⊕ Fin r) p
  let x : MvPolynomial (Unit ⊕ Fin r) F := X (.inl ())
  let q := u * x
  have hu : Computes u s := computes_rename _ hs
  have hq : Computes q (s + 2) := by
    obtain ⟨l, hl, j, hj, hout⟩ := hu
    let l' (k : ℕ) := if k < s then l k else if k = s then x else q
    have old {k : ℕ} (hk : k < s) : l' k = l k := if_pos hk
    have hx : l' s = x := by simp [l']
    have last : l' (s + 1) = q := by
      simp [l', show ¬s + 1 < s by omega]
    refine ⟨l', ?_, s + 1, by omega, last⟩
    intro k hk
    by_cases h : k < s
    · rcases hl k h with ⟨i, hi⟩ | ⟨c, hc⟩ |
          ⟨i, hi, t, ht, he⟩ | ⟨i, hi, t, ht, he⟩
      · exact Or.inl ⟨i, (old h).trans hi⟩
      · exact Or.inr (Or.inl ⟨c, (old h).trans hc⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨i, hi, t, ht, by
          simpa only [old h, old (hi.trans h), old (ht.trans h)] using he⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨i, hi, t, ht, by
          simpa only [old h, old (hi.trans h), old (ht.trans h)] using he⟩))
    · rcases (show k = s ∨ k = s + 1 by omega) with rfl | rfl
      · exact Or.inl ⟨.inl (), hx⟩
      · refine Or.inr (Or.inr (Or.inr ⟨j, by omega, s, by omega, ?_⟩))
        rw [last, old hj, hout, hx] <;> rfl
  have hdq : q.totalDegree ≤ d + 1 := by
    apply (MvPolynomial.totalDegree_mul u x).trans
    apply Nat.add_le_add
    · exact (MvPolynomial.totalDegree_rename_le _ _).trans hd
    · simp [x]
  have scaled (v : Fin r → Polynomial F) :
      aeval (sub v) q = aeval v p * Polynomial.X := by
    simp only [q, u, x, map_mul, renamed, aeval_X] <;> rfl
  let bit (e : Fin r → Bool) (i : Fin r) := Polynomial.C (if e i then (1 : F) else 0)
  have bit0 (e : Fin r → Bool) (i : Fin r) :
      (bit e i).coeff 0 = if e i then (1 : F) else 0 := by
    cases h : e i <;> simp [bit, h]
  have H := rule q hq hdq
  change MvPolynomial.eval (fun k => aeval (sub (z k)) q) D =
    ∑ e : Fin r → Bool, aeval (sub (bit e)) q at H
  simp only [scaled] at H
  calc
    _ = (MvPolynomial.eval (fun k => aeval (z k) p * Polynomial.X) D).coeff 1 := by
      simpa only [scalar, hb, zero_add] using ((hw (fun k => aeval (z k) p)).2).symm
    _ = _ := by
      rw [H]
      have hsum (t : Finset (Fin r → Bool)) :
          (∑ e ∈ t, aeval (bit e) p * Polynomial.X).coeff 1 =
            ∑ e ∈ t, MvPolynomial.eval (fun i => if e i then (1 : F) else 0) p := by
        induction t using Finset.induction_on with
        | empty => simp
        | @insert e t he ih =>
          simp only [Finset.sum_insert he, Polynomial.coeff_add, ih, tail1, scalar, bit0]
      exact hsum Finset.univ
```
