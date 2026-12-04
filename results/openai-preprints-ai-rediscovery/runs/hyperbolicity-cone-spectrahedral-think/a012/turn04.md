```lean
set_option maxHeartbeats 1600000 in
private theorem marked_eval_norm_bound (P : Polynomial ℂ)
    (hP : ∀ r : ℂ, P.IsRoot r → r.im = 0)
    (u v : ℂ) (hu : u.im ≠ 0) :
    ‖P.eval v‖ ≤ (1 + ‖v - u‖ / |u.im|) ^ P.natDegree * ‖P.eval u‖ := by
  classical
  let K := 1 + ‖v - u‖ / |u.im|
  have hK : 0 ≤ K := add_nonneg zero_le_one
    (div_nonneg (norm_nonneg _) (abs_nonneg _))
  have hfac (r : ℂ) (hr : r.im = 0) : ‖v - r‖ ≤ K * ‖u - r‖ := by
    have hi : |u.im| ≤ ‖u - r‖ := by
      simpa only [Complex.sub_im, hr, sub_zero] using Complex.abs_im_le_norm (u - r)
    have hm := mul_le_mul_of_nonneg_left hi
      (div_nonneg (norm_nonneg (v - u)) (abs_nonneg u.im))
    rw [div_mul_cancel₀ _ (abs_ne_zero.mpr hu)] at hm
    calc
      ‖v - r‖ = ‖(v - u) + (u - r)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖v - u‖ + ‖u - r‖ := norm_add_le _ _
      _ ≤ K * ‖u - r‖ := by
        dsimp only [K]
        rw [add_mul, one_mul]
        linarith only [hm]
  suffices H : ∀ n : ℕ, ∀ p : Polynomial ℂ, p.natDegree = n →
      (∀ r : ℂ, p.IsRoot r → r.im = 0) →
      ‖p.eval v‖ ≤ K ^ n * ‖p.eval u‖ from H _ P rfl hP
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro p hp hr
    by_cases hn : n = 0
    · have he : p = Polynomial.C (p.coeff 0) := by
        first
        | exact Polynomial.eq_C_of_natDegree_eq_zero (hp.trans hn)
        | conv_lhs => rw [p.as_sum_range_C_mul_X_pow]
          simp [hp, hn]
      rw [hn, he] <;> simp
    · have hdeg : p.natDegree ≠ 0 := fun h => hn (hp.symm.trans h)
      have hpos : 0 < p.natDegree := Nat.pos_of_ne_zero hdeg
      have hp0 : p ≠ 0 := by
        rintro rfl
        exact hdeg (by simp)
      obtain ⟨r, hroot⟩ : ∃ r : ℂ, p.IsRoot r := by
        first
        | exact IsAlgClosed.exists_root p hdeg
        | apply IsAlgClosed.exists_root <;> assumption
        | apply Complex.exists_root <;> assumption
        | apply Complex.exists_root <;>
            rw [Polynomial.degree_eq_natDegree hp0] <;> exact_mod_cast hpos
        | apply IsAlgClosed.exists_root <;>
            rw [Polynomial.degree_eq_natDegree hp0] <;> exact_mod_cast hpos
        | exact?
      obtain ⟨q, he⟩ := Polynomial.dvd_iff_isRoot.mpr hroot
      have hq : q ≠ 0 := by
        intro hz
        apply hdeg
        simp [he, hz]
      have hlin : (Polynomial.X - Polynomial.C r : Polynomial ℂ) ≠ 0 := by
        first
        | exact Polynomial.X_sub_C_ne_zero r
        | intro hz
          simpa using congrArg Polynomial.natDegree hz
      have hsize : 1 + q.natDegree = n := by
        rw [he, Polynomial.natDegree_mul hlin hq] at hp
        simpa using hp
      have hqr (w : ℂ) (hw : q.IsRoot w) : w.im = 0 := by
        apply hr
        change q.eval w = 0 at hw
        change p.eval w = 0
        rw [he, Polynomial.eval_mul, hw, mul_zero]
      have hqv := ih q.natDegree (by omega) q rfl hqr
      calc
        ‖p.eval v‖ = ‖v - r‖ * ‖q.eval v‖ := by
          simp only [he, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
            Polynomial.eval_C, norm_mul]
        _ ≤ (K * ‖u - r‖) * (K ^ q.natDegree * ‖q.eval u‖) :=
          mul_le_mul (hfac r (hr r hroot)) hqv (norm_nonneg _)
            (mul_nonneg hK (norm_nonneg _))
        _ = K ^ n * ‖p.eval u‖ := by
          rw [← hsize, pow_add, pow_one, he]
          simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
            Polynomial.eval_C, norm_mul]
          ring

set_option maxHeartbeats 1600000 in
theorem marked_family_slope_real_roots (f a : Polynomial ℝ) (ha : a ≠ 0)
    (hf : ∀ (s : ℝ) (w : ℂ),
      Polynomial.aeval w (f - Polynomial.C s * a) = 0 → w.im = 0)
    (u : ℂ) (hu : Polynomial.aeval u a = 0) : u.im = 0 := by
  classical
  by_contra hi
  let A := a.map (algebraMap ℝ ℂ)
  let F := f.map (algebraMap ℝ ℂ)
  let L (s : ℝ) := F - Polynomial.C (s : ℂ) * A
  have hAu : A.eval u = 0 := by
    dsimp only [A]
    rw [Polynomial.eval_map]
    exact hu
  have hA : A ≠ 0 := by
    intro hz
    apply ha
    apply Polynomial.ext
    intro k
    have hc : (algebraMap ℝ ℂ) (a.coeff k) = 0 := by
      simpa only [A, Polynomial.coeff_map, Polynomial.coeff_zero] using
        congrArg (fun p : Polynomial ℂ => p.coeff k) hz
    rw [Polynomial.coeff_zero]
    exact (algebraMap ℝ ℂ).injective (hc.trans (map_zero _).symm)
  obtain ⟨v, hv⟩ : ∃ v : ℂ, A.eval v ≠ 0 := by
    by_contra! hz
    apply hA
    apply Polynomial.funext
    intro w
    simpa using hz w
  let K := 1 + ‖v - u‖ / |u.im|
  let n := max F.natDegree A.natDegree
  let B := K ^ n * ‖F.eval u‖
  have hK : 1 ≤ K := by
    dsimp only [K]
    linarith only [div_nonneg (norm_nonneg (v - u)) (abs_nonneg u.im)]
  have hB : 0 ≤ B := mul_nonneg (pow_nonneg (zero_le_one.trans hK) _) (norm_nonneg _)
  have bound (s : ℝ) : ‖F.eval v - (s : ℂ) * A.eval v‖ ≤ B := by
    have he : L s = (f - Polynomial.C s * a).map (algebraMap ℝ ℂ) := by
      simp [L, F, A]
    have hr (w : ℂ) (hw : (L s).IsRoot w) : w.im = 0 := by
      apply hf s w
      change (L s).eval w = 0 at hw
      rw [he, Polynomial.eval_map] at hw
      exact hw
    have hd : (L s).natDegree ≤ n := by
      change (F - Polynomial.C (s : ℂ) * A).natDegree ≤ max F.natDegree A.natDegree
      refine (Polynomial.natDegree_sub_le _ _).trans (max_le_max le_rfl ?_)
      simpa using (Polynomial.natDegree_mul_le :
        (Polynomial.C (s : ℂ) * A).natDegree ≤
          (Polynomial.C (s : ℂ)).natDegree + A.natDegree)
    calc
      ‖F.eval v - (s : ℂ) * A.eval v‖ = ‖(L s).eval v‖ := by simp [L]
      _ ≤ K ^ (L s).natDegree * ‖(L s).eval u‖ := marked_eval_norm_bound _ hr u v hi
      _ ≤ B := by
        have hz : (L s).eval u = F.eval u := by simp [L, hAu]
        rw [hz]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hK hd) (norm_nonneg _)
  let s := (B + ‖F.eval v‖ + 1) / ‖A.eval v‖
  have hav : 0 < ‖A.eval v‖ := norm_pos_iff.mpr hv
  have hs : 0 ≤ s :=
    div_nonneg (add_nonneg (add_nonneg hB (norm_nonneg _)) zero_le_one) hav.le
  have he : s * ‖A.eval v‖ = B + ‖F.eval v‖ + 1 := div_mul_cancel₀ _ hav.ne'
  have hl : s * ‖A.eval v‖ ≤ ‖F.eval v‖ + B := calc
    s * ‖A.eval v‖ = ‖(s : ℂ) * A.eval v‖ := by simp [abs_of_nonneg hs]
    _ = ‖F.eval v - (F.eval v - (s : ℂ) * A.eval v)‖ := by congr 1 <;> ring
    _ ≤ ‖F.eval v‖ + ‖F.eval v - (s : ℂ) * A.eval v‖ := norm_sub_le _ _
    _ ≤ ‖F.eval v‖ + B := add_le_add_left (bound s) _
  rw [he] at hl
  linarith only [hl]
```
