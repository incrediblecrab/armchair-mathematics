```lean
theorem exists_boolean_multilinear_extension_verifier
    {F V : Type} [Field F] {r s : ℕ}
    (p : MvPolynomial (V ⊕ Fin r) F) (hp : Computes p s) :
    ∃ q : MvPolynomial ((V ⊕ Fin r) ⊕ Fin r) F,
      Computes q (s + 16 * r + 2) ∧
      q.totalDegree ≤ p.totalDegree + 2 * r ∧
      ∀ e : Fin r → Bool,
        aeval (Sum.elim (X : V ⊕ Fin r → MvPolynomial (V ⊕ Fin r) F)
          (fun i => if e i then 1 else 0)) q =
        aeval (Sum.elim (fun v : V => (X (.inl v) : MvPolynomial (V ⊕ Fin r) F))
          (fun i => if e i then 1 else 0)) p *
          ∏ i : Fin r, (if e i then X (.inr i) else 1 - X (.inr i)) := by
  classical
  let W := (V ⊕ Fin r) ⊕ Fin r
  let A := MvPolynomial W F
  have leaf {z : A}
      (hz : (∃ v : W, z = X v) ∨ ∃ a : F, z = C a) : Computes z 1 := by
    refine ⟨fun _ => z, fun _ _ => ?_, 0, by decide, rfl⟩
    exact hz.elim Or.inl (fun h => Or.inr (Or.inl h))
  have cg (a : F) : Computes (C a : A) 1 := leaf (Or.inr ⟨a, rfl⟩)
  have xg (v : W) : Computes (X v : A) 1 := leaf (Or.inl ⟨v, rfl⟩)
  have join {u v : A} {n m : ℕ} (hu : Computes u n) (hv : Computes v m)
      (mult : Bool) : Computes (if mult then u * v else u + v) (n + m + 1) := by
    obtain ⟨l, hl, a, ha, hout⟩ := hu
    obtain ⟨g, hg, b, hb, gout⟩ := hv
    let L (t : ℕ) : A :=
      if t < n then l t else if t < n + m then g (t - n)
      else if mult then u * v else u + v
    have left (i : ℕ) (hi : i < n) : L i = l i := by simp [L, hi]
    have right (j : ℕ) (hj : j < m) : L (n + j) = g j := by
      simp [L, show ¬ n + j < n by omega, show n + j < n + m by omega]
    have last : L (n + m) = (if mult then u * v else u + v) := by
      simp [L, show ¬ n + m < n by omega]
    refine ⟨L, ?_, n + m, by omega, last⟩
    intro t ht
    by_cases h₁ : t < n
    · rw [left t h₁]
      rcases hl t h₁ with h | h | ⟨i, hi, j, hj, h⟩ | ⟨i, hi, j, hj, h⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl ⟨i, hi, j, hj, by
          simpa only [left i (hi.trans h₁), left j (hj.trans h₁)] using h⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨i, hi, j, hj, by
          simpa only [left i (hi.trans h₁), left j (hj.trans h₁)] using h⟩))
    · by_cases h₂ : t < n + m
      · let d := t - n
        have hd : d < m := by dsimp [d]; omega
        have he : t = n + d := by dsimp [d]; omega
        rw [he, right d hd]
        rcases hg d hd with h | h | ⟨i, hi, j, hj, h⟩ | ⟨i, hi, j, hj, h⟩
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl ⟨n + i, by omega, n + j, by omega, by
            simpa only [right i (hi.trans hd), right j (hj.trans hd)] using h⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨n + i, by omega, n + j, by omega, by
            simpa only [right i (hi.trans hd), right j (hj.trans hd)] using h⟩))
      · have he : t = n + m := by omega
        subst t
        have hu' := (left a ha).trans hout
        have hv' := (right b hb).trans gout
        cases mult with
        | false =>
          exact Or.inr (Or.inr (Or.inl ⟨a, by omega, n + b, by omega, by
            rw [last, hu', hv'] <;> simp⟩))
        | true =>
          exact Or.inr (Or.inr (Or.inr ⟨a, by omega, n + b, by omega, by
            rw [last, hu', hv'] <;> simp⟩))
  have ag {u v : A} {n m : ℕ} (hu : Computes u n) (hv : Computes v m) :
      Computes (u + v) (n + m + 1) := join hu hv false
  have mg {u v : A} {n m : ℕ} (hu : Computes u n) (hv : Computes v m) :
      Computes (u * v) (n + m + 1) := join hu hv true
  let y (i : Fin r) : A := X (.inl (.inr i))
  let b (i : Fin r) : A := X (.inr i)
  let compl (z : A) : A := C (1 : F) + C (-1 : F) * z
  let factor (i : Fin r) := y i * b i + compl (y i) * compl (b i)
  have complG {z : A} (hz : Computes z 1) : Computes (compl z) 5 :=
    ag (cg 1) (mg (cg (-1)) hz)
  have factorG (i : Fin r) : Computes (factor i) 15 :=
    ag (mg (xg (.inl (.inr i))) (xg (.inr i)))
      (mg (complG (xg (.inl (.inr i)))) (complG (xg (.inr i))))
  have md (u v : A) : (u * v).totalDegree ≤ u.totalDegree + v.totalDegree := by
    first | exact MvPolynomial.totalDegree_mul _ _ | exact MvPolynomial.totalDegree_mul_le _ _
  have ad (u v : A) : (u + v).totalDegree ≤ max u.totalDegree v.totalDegree := by
    first | exact MvPolynomial.totalDegree_add _ _ | exact MvPolynomial.totalDegree_add_le _ _
  have complD {z : A} (hz : z.totalDegree ≤ 1) : (compl z).totalDegree ≤ 1 := by
    apply (ad _ _).trans
    apply max_le
    · simp
    · exact (md _ _).trans (by simpa using hz)
  have factorD (i : Fin r) : (factor i).totalDegree ≤ 2 := by
    have hy : (y i).totalDegree ≤ 1 := by simp [y]
    have hb : (b i).totalDegree ≤ 1 := by simp [b]
    exact (ad _ _).trans (max_le ((md _ _).trans (Nat.add_le_add hy hb))
      ((md _ _).trans (Nat.add_le_add (complD hy) (complD hb))))
  have prodBounds (t : Finset (Fin r)) :
      Computes (∏ i ∈ t, factor i) (1 + 16 * t.card) ∧
      (∏ i ∈ t, factor i).totalDegree ≤ 2 * t.card := by
    induction t using Finset.induction_on with
    | empty =>
      simpa using (show Computes (1 : A) 1 ∧ (1 : A).totalDegree ≤ 0 from
        ⟨by simpa using cg 1, by simp⟩)
    | @insert i t hi ih =>
      have hcard : (insert i t).card = t.card + 1 := by simp [hi]
      simp only [Finset.prod_insert hi, hcard]
      constructor
      · convert mg (factorG i) ih.1 using 1 <;> omega
      · exact (md _ _).trans (by have h := factorD i; have h' := ih.2; omega)
  let emb : V ⊕ Fin r → W := Sum.elim (fun v => .inl (.inl v)) Sum.inr
  obtain ⟨hG, hD⟩ := prodBounds Finset.univ
  simp only [Finset.card_univ, Fintype.card_fin] at hG hD
  refine ⟨rename emb p * ∏ i, factor i, ?_, ?_, ?_⟩
  · convert mg (computes_rename emb hp) hG using 1 <;> omega
  · exact (md _ _).trans (Nat.add_le_add (MvPolynomial.totalDegree_rename_le _ _) hD)
  · intro e
    let plug : W → MvPolynomial (V ⊕ Fin r) F :=
      Sum.elim (X : V ⊕ Fin r → MvPolynomial (V ⊕ Fin r) F)
        (fun i : Fin r => if e i then 1 else 0)
    let args : V ⊕ Fin r → MvPolynomial (V ⊕ Fin r) F :=
      Sum.elim (fun v : V => X (.inl v)) (fun i => if e i then 1 else 0)
    let φ : A →ₐ[F] MvPolynomial (V ⊕ Fin r) F := aeval plug
    let ψ : MvPolynomial (V ⊕ Fin r) F →ₐ[F] MvPolynomial (V ⊕ Fin r) F := aeval args
    have φX (j : W) : φ (X j) = plug j := by
      change aeval plug (X j : MvPolynomial W F) = plug j
      simp only [MvPolynomial.aeval_X]
    have ψX (j : V ⊕ Fin r) : ψ (X j) = args j := by
      change aeval args (X j : MvPolynomial (V ⊕ Fin r) F) = args j
      simp only [MvPolynomial.aeval_X]
    have hcomp : φ.comp (rename emb) = ψ := by
      apply MvPolynomial.algHom_ext
      intro j
      change φ (rename emb (X j)) = ψ (X j)
      rw [MvPolynomial.rename_X, φX, ψX] <;> cases j <;> rfl
    have hp' : φ (rename emb p) = ψ p := DFunLike.congr_fun hcomp p
    have hy' (i : Fin r) : φ (y i) = X (.inr i) := φX (.inl (.inr i))
    have hb' (i : Fin r) : φ (b i) = (if e i then 1 else 0) := φX (.inr i)
    have hcompl (z : A) : φ (compl z) = 1 - φ z := by
      simp only [compl, map_add, map_mul, map_neg, map_one, neg_one_mul, sub_eq_add_neg]
    change φ (rename emb p * ∏ i, factor i) = ψ p * _
    rw [map_mul, hp', map_prod]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    calc
      φ (factor i) =
          φ (y i) * φ (b i) + φ (compl (y i)) * φ (compl (b i)) := by
            simp only [factor, map_add, map_mul]
      _ = _ := by
        simp only [hcompl, hy', hb']
        cases h : e i <;> simp [h]
```
