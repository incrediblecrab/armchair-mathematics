```lean
open scoped BigOperators Topology

theorem marked_upper_stable_of_real_shifts (a b : Polynomial ℂ)
    (ha : a ≠ 0) (hd : b.natDegree = a.natDegree + 1)
    {r : ℝ} (hr : 0 < r) (hl : b.leadingCoeff = (r : ℂ) * a.leadingCoeff)
    (hreal : ∀ (v : ℂ) (s : ℝ), 0 < v.im → b.eval v + (s : ℂ) * a.eval v ≠ 0)
    (u w : ℂ) (hu : 0 < u.im) (hw : 0 ≤ w.im) :
    b.eval u + w * a.eval u ≠ 0 := by
  classical
  intro hroot
  have hnotReal (v : ℂ) (hv : 0 < v.im) (hA : a.eval v ≠ 0) :
      (b.eval v / a.eval v).im ≠ 0 := by
    intro him
    have he : (((b.eval v / a.eval v).re : ℝ) : ℂ) = b.eval v / a.eval v :=
      Complex.ext rfl him.symm
    apply hreal v (-(b.eval v / a.eval v).re) hv
    rw [Complex.ofReal_neg, he, neg_mul, div_mul_cancel₀ _ hA]
    ring
  have huA : a.eval u ≠ 0 := by
    intro he
    apply hreal u 0 hu
    simpa [he] using hroot
  have hquot : b.eval u / a.eval u = -w := by
    apply (div_eq_iff huA).2
    linear_combination hroot
  have hbad : (b.eval u / a.eval u).im < 0 := by
    refine lt_of_le_of_ne ?_ (hnotReal u hu huA)
    rw [hquot, Complex.neg_im]
    linarith

  -- Perturb horizontally so that the entire ray through the test point avoids poles.
  let F (c : ℝ) := (b.eval (u + (c : ℂ)) / a.eval (u + (c : ℂ))).im
  have hF : ContinuousAt F 0 := by
    dsimp [F]
    fun_prop (disch := simpa using huA)
  have hn : ∀ᶠ c : ℝ in nhds 0, F c < 0 :=
    hF.eventually (show ∀ᶠ y : ℝ in nhds (F 0), y < 0 from
      Iio_mem_nhds (by simpa [F] using hbad))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hn
  let bad : Finset ℝ := a.roots.toFinset.image (fun v => v.re / v.im * u.im - u.re)
  obtain ⟨c, hcI, hc⟩ : ∃ c ∈ Set.Ioo (0 : ℝ) δ, c ∉ bad := by
    by_contra h
    apply Set.Ioo_infinite hδ
    apply bad.finite_toSet.subset
    intro x hx
    by_contra hx'
    exact h ⟨x, hx, hx'⟩
  let z : ℂ := u + (c : ℂ)
  have hz : 0 < z.im := by simpa [z] using hu
  have hz0 : z ≠ 0 := by
    intro he
    simpa [he] using hz
  have hgood (t : ℝ) (ht : 0 < t) : a.eval ((t : ℂ) * z) ≠ 0 := by
    intro he
    have hm : (t : ℂ) * z ∈ a.roots.toFinset :=
      Multiset.mem_toFinset.mpr ((Polynomial.mem_roots ha).2 he)
    apply hc
    refine Finset.mem_image.mpr ⟨_, hm, ?_⟩
    simp only [z, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.add_re, Complex.add_im, zero_mul, sub_zero, add_zero, zero_add]
    field_simp [ht.ne', hu.ne'] <;> ring

  -- Compactify the ray: at t = 0 only the leading terms survive.
  let L (p : Polynomial ℂ) (t : ℝ) :=
    ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k * z ^ k * (t : ℂ) ^ (p.natDegree - k)
  have L0 (p : Polynomial ℂ) : L p 0 = p.leadingCoeff * z ^ p.natDegree := by
    dsimp only [L]
    rw [Finset.sum_eq_single p.natDegree]
    · simp [Polynomial.leadingCoeff]
    · intro k hk hkn
      have hk' := Finset.mem_range.mp hk
      have he : p.natDegree - k ≠ 0 := by omega
      simp [zero_pow he]
    · simp
  have Ls (p : Polynomial ℂ) (t : ℝ) (ht : t ≠ 0) :
      L p t = (t : ℂ) ^ p.natDegree * p.eval (((t⁻¹ : ℝ) : ℂ) * z) := by
    have es (x : ℂ) :
        p.eval x = ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k * x ^ k := by
      first
      | exact Polynomial.eval_eq_sum_range ..
      | conv_lhs => rw [p.as_sum_range_C_mul_X_pow]
        simp [Polynomial.eval_finset_sum]
      | exact?
    rw [es, Finset.mul_sum]
    dsimp only [L]
    apply Finset.sum_congr rfl
    intro k hk
    have hk' : k ≤ p.natDegree := by
      have := Finset.mem_range.mp hk
      omega
    have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht
    rw [show (t : ℂ) ^ p.natDegree =
        (t : ℂ) ^ (p.natDegree - k) * (t : ℂ) ^ k by
      rw [← pow_add, Nat.sub_add_cancel hk']]
    simp only [Complex.ofReal_inv, mul_pow, inv_pow]
    field_simp [ht'] <;> ring

  have hlA : a.leadingCoeff ≠ 0 := by simpa using ha
  have hL (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : L a t ≠ 0 := by
    rcases ht.1.eq_or_lt with he | hp
    · rw [← he, L0]
      exact mul_ne_zero hlA (pow_ne_zero _ hz0)
    · rw [Ls _ _ hp.ne']
      exact mul_ne_zero (pow_ne_zero _ (by exact_mod_cast hp.ne')) (hgood _ (inv_pos.mpr hp))
  let g (t : ℝ) := (L b t / L a t).im
  have LC (p : Polynomial ℂ) : Continuous (L p) := by
    dsimp [L]
    fun_prop
  have gC : ContinuousOn g (Set.Icc 0 1) :=
    Complex.continuous_im.comp_continuousOn ((LC b).continuousOn.div (LC a).continuousOn hL)
  have g0 : 0 < g 0 := by
    have he : L b 0 / L a 0 = (r : ℂ) * z := by
      apply (div_eq_iff (hL 0 ⟨le_rfl, zero_le_one⟩)).2
      rw [L0, L0, hd, hl, pow_succ]
      ring
    change 0 < (L b 0 / L a 0).im
    rw [he]
    simpa [Complex.mul_im] using mul_pos hr hz
  have g1 : g 1 < 0 := by
    have hf : F c < 0 := by
      apply hball
      simpa [Real.dist_eq, abs_of_pos hcI.1] using hcI.2
    simpa [g, Ls a 1 one_ne_zero, Ls b 1 one_ne_zero, F, z] using hf
  obtain ⟨t, ht, hgt⟩ : (0 : ℝ) ∈ g '' Set.Icc 0 1 :=
    intermediate_value_Icc' zero_le_one gC ⟨g1.le, g0.le⟩
  have htpos : 0 < t := by
    rcases ht.1.eq_or_lt with h | h
    · rw [← h] at hgt
      exact (g0.ne' hgt).elim
    · exact h
  let y : ℂ := ((t⁻¹ : ℝ) : ℂ) * z
  have hy : 0 < y.im := by
    simpa [y, Complex.mul_im] using mul_pos (inv_pos.mpr htpos) hz
  have hAy : a.eval y ≠ 0 := hgood _ (inv_pos.mpr htpos)
  have he : L b t / L a t = (t : ℂ) * (b.eval y / a.eval y) := by
    apply (div_eq_iff (hL _ ht)).2
    rw [Ls _ _ htpos.ne', Ls _ _ htpos.ne', hd, pow_succ]
    change (t : ℂ) ^ a.natDegree * t * b.eval y =
      ((t : ℂ) * (b.eval y / a.eval y)) * ((t : ℂ) ^ a.natDegree * a.eval y)
    field_simp [hAy] <;> ring
  change (L b t / L a t).im = 0 at hgt
  rw [he] at hgt
  apply hnotReal y hy hAy
  simpa [Complex.mul_im, htpos.ne'] using hgt
```
