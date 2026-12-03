```lean
/-- If `2 * z = 1` and the verifier is multilinear in its witness variables,
Boolean summation costs at most two additional gates. The coefficient
polynomials in the multilinear expansion need not have small circuits. -/
theorem computes_boolean_sum_of_multiaffine
    {F V : Type} [CommSemiring F] {r s : ℕ} (z : F) (hz : 2 * z = 1)
    (g : MvPolynomial (V ⊕ Fin r) F) (hg : Computes g s)
    (hm : ∃ c : Finset (Fin r) → MvPolynomial V F,
      g = ∑ t : Finset (Fin r), rename (Sum.inl : V → V ⊕ Fin r) (c t) *
        ∏ i : Fin r, if i ∈ t then X (Sum.inr i) else 1) :
    Computes (∑ e : Fin r → Bool,
      aeval (Sum.elim X fun i => if e i then 1 else 0) g) (s + 2) := by
  classical
  obtain ⟨c, hc⟩ := hm
  let A (y : Fin r → MvPolynomial V F) :
      MvPolynomial (V ⊕ Fin r) F →ₐ[F] MvPolynomial V F := aeval (Sum.elim X y)
  let w (b : Bool) : MvPolynomial V F := if b then 1 else 0
  let m (t : Finset (Fin r)) : MvPolynomial (V ⊕ Fin r) F :=
    ∏ i : Fin r, if i ∈ t then X (Sum.inr i) else 1
  have expansion : g = ∑ t : Finset (Fin r),
      rename (Sum.inl : V → V ⊕ Fin r) (c t) * m t := hc
  have keep (y : Fin r → MvPolynomial V F) (p : MvPolynomial V F) :
      A y (rename (Sum.inl : V → V ⊕ Fin r) p) = p := by
    induction p using MvPolynomial.induction_on <;> simp_all [A]
  have am (y : Fin r → MvPolynomial V F) (t : Finset (Fin r)) :
      A y (m t) = ∏ i : Fin r, if i ∈ t then y i else 1 := by
    simp only [m, map_prod]
    apply Finset.prod_congr rfl
    intro i _
    by_cases hi : i ∈ t <;> simp [hi, A]
  have half : (2 : MvPolynomial V F) * C z = 1 := by
    simpa using congrArg (fun a : F => (C a : MvPolynomial V F)) hz
  have cube (t : Finset (Fin r)) :
      (∑ e : Fin r → Bool, A (fun i => w (e i)) (m t)) =
        C ((2 : F) ^ r) * A (fun _ => C z) (m t) := by
    simp only [am]
    let T (i : Fin r) (b : Bool) : MvPolynomial V F :=
      if i ∈ t then w b else 1
    change (∑ e : Fin r → Bool, ∏ i, T i (e i)) = _
    have distribute : (∑ e : Fin r → Bool, ∏ i, T i (e i)) =
        ∏ i : Fin r, ∑ b : Bool, T i b := by
      first
      | exact (Fintype.prod_sum T).symm
      | rw [Fintype.prod_sum]
      | simpa using (Finset.prod_univ_sum (fun _ : Fin r => (Finset.univ : Finset Bool)) T).symm
      | symm; exact?
    have scale : (C ((2 : F) ^ r) : MvPolynomial V F) =
        ∏ _i : Fin r, (2 : MvPolynomial V F) := by simp
    rw [distribute, scale, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    by_cases hi : i ∈ t <;> simp [T, hi, w, Fintype.sum_bool, half] <;> norm_num
  have sumid : (∑ e : Fin r → Bool, A (fun i => w (e i)) g) =
      C ((2 : F) ^ r) * A (fun _ => C z) g := by
    rw [expansion]
    simp only [map_sum, map_mul, keep]
    rw [Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t _
    rw [← Finset.mul_sum, cube]
    ac_rfl
  obtain ⟨l, hl, k, hk, hout⟩ := hg
  let B := A (fun _ => C z)
  let d : F := 2 ^ r
  let L (i : ℕ) : MvPolynomial V F :=
    if i < s then B (l i) else if i = s then C d else C d * B g
  have old {i : ℕ} (hi : i < s) : L i = B (l i) := by simp [L, hi]
  have scalar : L s = C d := by simp [L]
  have last : L (s + 1) = C d * B g := by simp [L]
  refine ⟨L, ?_, s + 1, by omega, last.trans sumid.symm⟩
  intro i hi
  by_cases his : i < s
  · rw [old his]
    rcases hl i his with ⟨v, hv⟩ | ⟨a, ha⟩ | ⟨u, hu, j, hj, he⟩ | ⟨u, hu, j, hj, he⟩
    · cases v with
      | inl v => exact Or.inl ⟨v, by simp [hv, B, A]⟩
      | inr j => exact Or.inr (Or.inl ⟨z, by simp [hv, B, A]⟩)
    · exact Or.inr (Or.inl ⟨a, by simp [ha, B, A]⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨u, hu, j, hj, by
        simp only [he, map_add, old (lt_trans hu his), old (lt_trans hj his)]⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨u, hu, j, hj, by
        simp only [he, map_mul, old (lt_trans hu his), old (lt_trans hj his)]⟩))
  · have hcases : i = s ∨ i = s + 1 := by omega
    rcases hcases with h | h <;> subst i
    · exact Or.inr (Or.inl ⟨d, scalar⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨s, by omega, k, by omega, by
        rw [last, scalar, old hk, hout]⟩))
```
