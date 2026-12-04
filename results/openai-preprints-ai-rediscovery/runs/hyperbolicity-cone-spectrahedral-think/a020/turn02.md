```lean
private theorem marked_line_shift {ι : Type} (p : MvPolynomial ι ℝ)
    (e y : ι → ℝ) (r : ℝ) (t : ℂ) :
    Polynomial.aeval t (linePolynomial p e (y + r • e)) =
      Polynomial.aeval (t - (r : ℂ)) (linePolynomial p e y) := by
  let F (v : ι → ℝ) (z : ℂ) : MvPolynomial ι ℝ →+* ℂ :=
    (Polynomial.aeval z : Polynomial ℝ →ₐ[ℝ] ℂ).toRingHom.comp
      (MvPolynomial.eval₂Hom Polynomial.C
        (fun i => Polynomial.C (e i) * Polynomial.X - Polynomial.C (v i)))
  change F (y + r • e) t p = F y (t - (r : ℂ)) p
  have hX (i : ι) : F (y + r • e) t (MvPolynomial.X i) =
      F y (t - (r : ℂ)) (MvPolynomial.X i) := by
    simp [F, smul_eq_mul] <;> push_cast <;> ring
  induction p using MvPolynomial.induction_on
  · simp [F]
  · rename_i p q hp hq
    simp only [map_add, hp, hq]
  · rename_i p i hp
    simp only [map_mul, hp, hX]

theorem marked_represented_root_profile {ι n : Type} [Fintype n]
    (p : MvPolynomial ι ℝ) (e x m : ι → ℝ) (hp : IsHyperbolic p e)
    (L : (ι → ℝ) →ₗ[ℝ] Matrix n n ℝ)
    (hL : ∀ y, y ∈ hyperbolicityCone p e ↔ (L y).PosSemidef)
    (hA : (L m).PosSemidef) (hA0 : L m ≠ 0) :
    ∃ f : ℝ → ℝ, Continuous f ∧ Antitone f ∧ (∀ u : ℝ, ∃ s, u < f s) ∧
      (∀ s : ℝ, IsGreatest
        {u : ℝ | Polynomial.aeval (-(u : ℂ)) (linePolynomial p e (x + s • m)) = 0}
        (f s)) ∧
      ∀ s R : ℝ, f s ≤ R ↔ (L (x + s • m + R • e)).PosSemidef := by
  classical
  let q (y : ι → ℝ) := (linePolynomial p e y).map (algebraMap ℝ ℂ)
  have ev (y : ι → ℝ) (t : ℂ) :
      (q y).eval t = Polynomial.aeval t (linePolynomial p e y) := by
    simp only [q, Polynomial.eval_map, Polynomial.aeval_def]
  have qne (y : ι → ℝ) : q y ≠ 0 := by
    intro hz
    have h : Polynomial.aeval Complex.I (linePolynomial p e y) = 0 := by
      rw [← ev, hz, Polynomial.eval_zero]
    simpa using hp.2.2 y Complex.I h
  let T (y : ι → ℝ) : Finset ℝ := (q y).roots.toFinset.image (fun t => -t.re)
  have mem (y : ι → ℝ) (u : ℝ) :
      u ∈ T y ↔ Polynomial.aeval (-(u : ℂ)) (linePolynomial p e y) = 0 := by
    simp only [T, Finset.mem_image, Multiset.mem_toFinset, Polynomial.mem_roots (qne y),
      Polynomial.IsRoot, ev]
    constructor
    · rintro ⟨t, ht, rfl⟩
      have hi := hp.2.2 y t ht
      have he : -((-t.re : ℝ) : ℂ) = t := by
        apply Complex.ext <;> simp [hi]
      rwa [he]
    · intro h
      exact ⟨_, h, by simp⟩
  have epi (y : ι → ℝ) (r : ℝ) :
      (∀ u ∈ T y, u ≤ r) ↔ (L (y + r • e)).PosSemidef := by
    rw [← hL]
    constructor
    · intro h t ht
      rw [marked_line_shift] at ht
      have hi : t.im = 0 := by simpa using hp.2.2 y (t - (r : ℂ)) ht
      refine ⟨hi, ?_⟩
      have he : -((r - t.re : ℝ) : ℂ) = t - (r : ℂ) := by
        apply Complex.ext <;> simp [hi] <;> ring
      have hu := h (r - t.re) ((mem y _).2 (by rw [he]; exact ht))
      linarith
    · intro h u hu
      have ht : Polynomial.aeval ((r : ℂ) - (u : ℂ))
          (linePolynomial p e (y + r • e)) = 0 := by
        rw [marked_line_shift, show (r : ℂ) - (u : ℂ) - r = -(u : ℂ) by ring]
        exact (mem y u).1 hu
      simpa [sub_nonneg] using (h _ ht).2
  have absorb (y : ι → ℝ) : ∃ r : ℝ, (L (y + r • e)).PosSemidef := by
    by_cases h : (T y).Nonempty
    · exact ⟨(T y).max' h, (epi y _).1 fun u hu => Finset.le_max' _ _ hu⟩
    · exact ⟨0, (epi y _).1 fun u hu => (h ⟨u, hu⟩).elim⟩
  obtain ⟨w, hw⟩ := glueQ_exists_pos hA hA0
  have hno : ¬ (L (-m)).PosSemidef := by
    intro h
    have hh := h.dotProduct_mulVec_nonneg w
    rw [← glueQ_eq, show L (-m) = (-1 : ℝ) • L m by simp, glueQ_smul] at hh
    linarith
  have tn (y : ι → ℝ) : (T y).Nonempty := by
    by_contra h
    obtain ⟨r, hr⟩ := absorb (-m - y)
    have hs := (epi y (-r)).1 (fun u hu => (h ⟨u, hu⟩).elim)
    apply hno
    have he : -m - y + r • e + (y + (-r) • e) = -m := by rw [neg_smul]; abel
    rw [← he, map_add]
    exact hr.add hs
  let f (s : ℝ) : ℝ := (T (x + s • m)).max' (tn _)
  have bound (s R : ℝ) : f s ≤ R ↔ (L (x + s • m + R • e)).PosSemidef := by
    rw [← epi]
    constructor
    · exact fun h u hu => (Finset.le_max' _ _ hu).trans h
    · exact fun h => h _ (Finset.max'_mem _ _)
  have step {y v : ι → ℝ} (hy : (L y).PosSemidef) (hv : (L v).PosSemidef)
      {t : ℝ} (ht : 0 ≤ t) : (L (y + t • v)).PosSemidef := by
    rw [map_add, map_smul]
    apply hy.add
    first
    | exact hv.smul ht
    | have hh := glue_shift_psd (H := (0 : Matrix n n ℝ)) (by rfl) hv t (fun z => by
        simpa [glueQ] using mul_nonneg ht
          (show 0 ≤ glueQ (L v) z from glueQ_eq _ _ ▸ hv.dotProduct_mulVec_nonneg z))
      simpa using hh
  have anti : Antitone f := by
    intro i j hij
    apply (bound j (f i)).2
    rw [show x + j • m + f i • e = (x + i • m + f i • e) + (j-i) • m by module]
    exact step ((bound i _).1 le_rfl) hA (sub_nonneg.mpr hij)
  obtain ⟨k, hk⟩ := absorb (-m)
  have back (i j : ℝ) (hij : i ≤ j) : f i ≤ f j + (j-i)*k := by
    apply (bound i _).2
    rw [show x + i • m + (f j + (j-i)*k) • e =
      (x + j • m + f j • e) + (j-i) • (-m + k • e) by module]
    exact step ((bound j _).1 le_rfl) hk (sub_nonneg.mpr hij)
  have dl (i j : ℝ) (hij : i ≤ j) : dist (f i) (f j) ≤ |k| * dist i j := by
    simp only [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (anti hij)),
      abs_of_nonpos (sub_nonpos.mpr hij)]
    linarith only [back i j hij,
      mul_le_mul_of_nonneg_left (le_abs_self k) (sub_nonneg.mpr hij)]
  have lip : LipschitzWith ⟨|k|, abs_nonneg k⟩ f := by
    apply lipschitzWith_iff_dist_le_mul.mpr
    intro i j
    rcases le_total i j with hij | hji
    · exact dl i j hij
    · rw [dist_comm (f i) (f j), dist_comm i j]
      exact dl j i hji
  refine ⟨f, lip.continuous, anti, ?_, ?_, bound⟩
  · intro R
    let s := -(glueQ (L (x + R • e)) w + 1) / glueQ (L m) w
    refine ⟨s, lt_of_not_ge fun h => ?_⟩
    have hh := ((bound s R).1 h).dotProduct_mulVec_nonneg w
    rw [← glueQ_eq, add_right_comm x (s • m) (R • e), map_add, map_smul,
      glueQ_add, glueQ_smul] at hh
    have he : s * glueQ (L m) w = -(glueQ (L (x + R • e)) w + 1) :=
      div_mul_cancel₀ _ hw.ne'
    linarith only [hh, he]
  · intro s
    exact ⟨(mem _ _).1 (Finset.max'_mem _ _), fun u hu => Finset.le_max' _ _ ((mem _ u).2 hu)⟩
```
