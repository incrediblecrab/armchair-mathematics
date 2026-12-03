```lean
open scoped BigOperators

theorem zeta_strip_approximant_edge_bound {N : ℕ} (hN : 1 ≤ N)
    {s t : ℂ} {a d : ℝ} (hs : a ≤ s.re) (ht : a ≤ t.re)
    (hd : 0 < d) (hds : d ≤ ‖s - 1‖) (hdt : d ≤ ‖t - 1‖) :
    let A : ℂ → ℂ := fun z =>
      (∑ k ∈ Finset.Ico 1 N, (k : ℂ) ^ (-z)) + (N : ℂ) ^ (1 - z) / (z - 1)
    ‖A s - A t‖ ≤
      ((∑ k ∈ Finset.Ico 1 N, Real.log (k : ℝ) * (k : ℝ) ^ (-a)) +
        (N : ℝ) ^ (1 - a) * (Real.log (N : ℝ) / d + 1 / d ^ 2)) * ‖s - t‖ := by
  let S : Set ℂ := {z | a ≤ z.re}
  have hS : Convex ℝ S := by
    apply convex_halfSpace_ge (f := Complex.re)
    constructor <;> intros <;> simp
  have hsS : s ∈ S := hs
  have htS : t ∈ S := ht
  let T (k : ℕ) (v : ℝ) (z : ℂ) := (k : ℂ) ^ ((v : ℂ) - z)
  have he (k : ℕ) (hk : 1 ≤ k) (v : ℝ) :
      T k v = fun z : ℂ =>
        Complex.exp ((Real.log (k : ℝ) : ℂ) * ((v : ℂ) - z)) := by
    have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
    have hl : Complex.log (k : ℂ) = (Real.log (k : ℝ) : ℂ) := by
      simpa using (Complex.ofReal_log (show 0 ≤ (k : ℝ) by positivity)).symm
    funext z
    simp only [T, Complex.cpow_def_of_ne_zero hk0, hl] <;> rw [mul_comm]
  have hnorm (k : ℕ) (hk : 1 ≤ k) (v : ℝ) (z : ℂ) (hz : z ∈ S) :
      ‖T k v z‖ ≤ (k : ℝ) ^ (v - a) := by
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hk0 : (0 : ℝ) < k := lt_of_lt_of_le zero_lt_one hk'
    rw [he k hk v, Complex.norm_exp, Real.rpow_def_of_pos hk0]
    apply Real.exp_le_exp.mpr
    change a ≤ z.re at hz
    simpa only [Complex.mul_re, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero] using
      mul_le_mul_of_nonneg_left (sub_le_sub_left hz v) (Real.log_nonneg hk')
  have hder (k : ℕ) (hk : 1 ≤ k) (v : ℝ) (z : ℂ) :
      HasDerivAt (T k v) (T k v z * (-(Real.log (k : ℝ) : ℂ))) z := by
    rw [he k hk v]
    convert ((((hasDerivAt_id z).const_sub (v : ℂ)).const_mul
      (Real.log (k : ℝ) : ℂ)).cexp) using 1 <;> simp [id] <;> ring
  have hvar (k : ℕ) (hk : 1 ≤ k) (v : ℝ) :
      ‖T k v s - T k v t‖ ≤
        (Real.log (k : ℝ) * (k : ℝ) ^ (v - a)) * ‖s - t‖ := by
    have hl : 0 ≤ Real.log (k : ℝ) :=
      Real.log_nonneg (show (1 : ℝ) ≤ k by exact_mod_cast hk)
    have hb (z : ℂ) (hz : z ∈ S) :
        ‖T k v z * (-(Real.log (k : ℝ) : ℂ))‖ ≤
          Real.log (k : ℝ) * (k : ℝ) ^ (v - a) := by
      calc
        _ = ‖T k v z‖ * Real.log (k : ℝ) := by
          simp only [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hl]
        _ ≤ (k : ℝ) ^ (v - a) * Real.log (k : ℝ) :=
          mul_le_mul_of_nonneg_right (hnorm k hk v z hz) hl
        _ = _ := mul_comm _ _
    have hf (z : ℂ) (_ : z ∈ S) :
        HasDerivWithinAt (T k v) (T k v z * (-(Real.log (k : ℝ) : ℂ))) S z :=
      (hder k hk v z).hasDerivWithinAt
    first
    | exact hS.norm_image_sub_le_of_norm_hasDerivWithin_le hf hb htS hsS
    | exact hS.norm_image_sub_le_of_norm_hasDerivWithin_le hf hb hsS htS
    | exact hS.norm_image_sub_le_of_norm_hasFDerivWithin_le
        (fun z hz => (hf z hz).hasFDerivWithinAt)
        (fun z hz => by simpa using hb z hz) htS hsS
  have hsum :
      ‖(∑ k ∈ Finset.Ico 1 N, T k 0 s) - (∑ k ∈ Finset.Ico 1 N, T k 0 t)‖ ≤
        (∑ k ∈ Finset.Ico 1 N, Real.log (k : ℝ) * (k : ℝ) ^ (-a)) * ‖s - t‖ := by
    rw [← Finset.sum_sub_distrib, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
    simpa only [zero_sub] using hvar k (Finset.mem_Ico.mp hk).1 0
  have hs0 : s - 1 ≠ 0 := norm_pos_iff.mp (hd.trans_le hds)
  have ht0 : t - 1 ≠ 0 := norm_pos_iff.mp (hd.trans_le hdt)
  have hdd : d ^ 2 ≤ ‖s - 1‖ * ‖t - 1‖ := by
    simpa only [pow_two] using mul_le_mul hds hdt hd.le (norm_nonneg (s - 1))
  have h₁ :
      ‖T N 1 s - T N 1 t‖ / ‖s - 1‖ ≤
        ((Real.log (N : ℝ) * (N : ℝ) ^ (1 - a)) * ‖s - t‖) / d :=
    (div_le_div_of_nonneg_left (norm_nonneg _) hd hds).trans
      (div_le_div_of_nonneg_right (hvar N hN 1) hd.le)
  have h₂ :
      (‖T N 1 t‖ * ‖s - t‖) / (‖s - 1‖ * ‖t - 1‖) ≤
        ((N : ℝ) ^ (1 - a) * ‖s - t‖) / d ^ 2 :=
    (div_le_div_of_nonneg_left (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (pow_pos hd 2) hdd).trans
      (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hnorm N hN 1 t htS) (norm_nonneg _))
        (sq_nonneg d))
  have hsplit :
      T N 1 s / (s - 1) - T N 1 t / (t - 1) =
        (T N 1 s - T N 1 t) / (s - 1) +
        T N 1 t * (t - s) / ((s - 1) * (t - 1)) := by
    field_simp [hs0, ht0] <;> ring
  have hquot :
      ‖T N 1 s / (s - 1) - T N 1 t / (t - 1)‖ ≤
        ((N : ℝ) ^ (1 - a) * (Real.log (N : ℝ) / d + 1 / d ^ 2)) * ‖s - t‖ := by
    rw [hsplit]
    calc
      _ ≤ _ := norm_add_le _ _
      _ = ‖T N 1 s - T N 1 t‖ / ‖s - 1‖ +
          (‖T N 1 t‖ * ‖s - t‖) / (‖s - 1‖ * ‖t - 1‖) := by
        simp only [norm_div, norm_mul, norm_sub_rev t s]
      _ ≤ _ := add_le_add h₁ h₂
      _ = _ := by ring
  simpa only [T, Complex.ofReal_zero, Complex.ofReal_one, zero_sub,
    add_sub_add_comm, add_mul] using
    (norm_add_le
      ((∑ k ∈ Finset.Ico 1 N, T k 0 s) - (∑ k ∈ Finset.Ico 1 N, T k 0 t))
      (T N 1 s / (s - 1) - T N 1 t / (t - 1))).trans (add_le_add hsum hquot)
```
