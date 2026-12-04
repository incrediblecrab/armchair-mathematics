```lean
theorem hyperbolicityCone_threshold_iff {ι : Type}
    (p : MvPolynomial ι ℝ) (e x : ι → ℝ) (hp : IsHyperbolic p e) (m : ℝ) :
    (∀ s : ℝ, x - s • e ∈ hyperbolicityCone p e ↔ s ≤ m) ↔
      (linePolynomial p e x).eval m = 0 ∧
        ∀ r : ℝ, (linePolynomial p e x).eval r = 0 → m ≤ r := by
  classical
  have shift (f : MvPolynomial ι ℝ) (s : ℝ) (z : ℂ) :
      Polynomial.aeval z (linePolynomial f e (x - s • e)) =
        Polynomial.aeval (z + (s : ℂ)) (linePolynomial f e x) := by
    induction f using MvPolynomial.induction_on
    · simp [linePolynomial]
    · rename_i f g hf hg
      simp only [linePolynomial, MvPolynomial.eval₂_add, map_add] at hf hg ⊢
      rw [hf, hg]
    · rename_i f i hf
      simp only [linePolynomial, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X,
        map_mul, map_sub, Polynomial.aeval_C, Polynomial.aeval_X, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul] at hf ⊢
      rw [hf]
      push_cast <;> ring
  have real_eval (f : Polynomial ℝ) (r : ℝ) :
      Polynomial.aeval (r : ℂ) f = ((f.eval r : ℝ) : ℂ) := by
    induction f using Polynomial.induction_on' with
    | add f g hf hg =>
      simp only [map_add, Polynomial.eval_add, Complex.ofReal_add, hf, hg]
    | monomial n a =>
      simp [Polynomial.aeval_def, Polynomial.eval₂_monomial, Polynomial.eval_monomial]
  have cut (s : ℝ) :
      x - s • e ∈ hyperbolicityCone p e ↔
        ∀ r : ℝ, (linePolynomial p e x).eval r = 0 → s ≤ r := by
    constructor
    · intro h r hr
      have hz : Polynomial.aeval ((r : ℂ) - (s : ℂ))
          (linePolynomial p e (x - s • e)) = 0 := by
        rw [shift, sub_add_cancel, real_eval, hr, Complex.ofReal_zero]
      simpa only [Complex.sub_re, Complex.ofReal_re, sub_nonneg] using (h _ hz).2
    · intro h t ht
      rw [shift] at ht
      have ti : t.im = 0 := by simpa using hp.2.2 x _ ht
      have he : ((t.re + s : ℝ) : ℂ) = t + (s : ℂ) := by
        apply Complex.ext <;> simp [ti]
      have hz : (linePolynomial p e x).eval (t.re + s) = 0 := by
        apply Complex.ofReal_injective
        rw [← real_eval, he, ht, Complex.ofReal_zero]
      exact ⟨ti, by linarith [h _ hz]⟩
  constructor
  · intro hm
    have low := (cut m).1 ((hm m).2 le_rfl)
    refine ⟨?_, low⟩
    have hn : linePolynomial p e x ≠ 0 := by
      intro hzero
      have hi := hp.2.2 x Complex.I (by simp only [hzero, map_zero])
      simpa using hi
    let S := (linePolynomial p e x).roots.toFinset
    have hS (r : ℝ) : r ∈ S ↔ (linePolynomial p e x).eval r = 0 := by
      simpa only [S, Multiset.mem_toFinset] using
        (Polynomial.mem_roots hn : r ∈ (linePolynomial p e x).roots ↔
          (linePolynomial p e x).IsRoot r)
    have hSn : S.Nonempty := by
      by_contra h
      have he : x - (m + 1) • e ∈ hyperbolicityCone p e :=
        (cut _).2 (fun r hr => (h ⟨r, (hS r).2 hr⟩).elim)
      linarith [(hm _).1 he]
    let r := S.min' hSn
    have hh : (linePolynomial p e x).eval r = 0 :=
      (hS r).1 (S.min'_mem hSn)
    have hr : r ≤ m :=
      (hm r).1 ((cut r).2 (fun u hu => S.min'_le u ((hS u).2 hu)))
    exact le_antisymm hr (low r hh) ▸ hh
  · rintro ⟨hm, hlo⟩ s
    rw [cut]
    exact ⟨fun h => h m hm, fun hs r hr => hs.trans (hlo r hr)⟩
```
