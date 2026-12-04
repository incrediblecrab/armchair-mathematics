```lean
noncomputable def dnChProduct (b : ℝ) (i N : ℕ) : ℝ :=
  ∏ k ∈ Finset.range N, ((i : ℝ) - k) / ((i : ℝ) + b + k)

noncomputable def dnChEntry (b : ℝ) (i m : ℕ) : ℝ :=
  dnChProduct b i m / ((i : ℝ) + b + m)

theorem dnChProduct_zero {b : ℝ} {i N : ℕ} (hi : i < N) :
    dnChProduct b i N = 0 := by
  unfold dnChProduct
  exact Finset.prod_eq_zero (Finset.mem_range.mpr hi) (by simp)

theorem dnChEntry_diag_pos {b : ℝ} (hb : 0 < b) (i : ℕ) :
    0 < dnChEntry b i i := by
  unfold dnChEntry dnChProduct
  apply div_pos _ (by positivity)
  apply Finset.prod_pos
  intro k hk
  exact div_pos (sub_pos.mpr (by exact_mod_cast Finset.mem_range.mp hk)) (by positivity)

theorem dnCh_resolution {b : ℝ} (hb : 0 < b) (i j N : ℕ) :
    ((i : ℝ) + j + b) * (∑ m ∈ Finset.range N,
      (b + 2*(m : ℝ)) * dnChEntry b i m * dnChEntry b j m) +
      dnChProduct b i N * dnChProduct b j N = 1 := by
  induction N with
  | zero => simp [dnChProduct]
  | succ N ih =>
    have step :
        ((i : ℝ) + j + b) *
          ((b + 2*(N : ℝ)) * dnChEntry b i N * dnChEntry b j N) +
          dnChProduct b i (N+1) * dnChProduct b j (N+1) =
          dnChProduct b i N * dnChProduct b j N := by
      have hs (r : ℕ) : dnChProduct b r (N+1) =
          dnChProduct b r N * (((r : ℝ) - N) / ((r : ℝ) + b + N)) :=
        Finset.prod_range_succ _ _
      rw [hs i, hs j]
      unfold dnChEntry
      field_simp [show (i : ℝ) + b + N ≠ 0 by positivity,
        show (j : ℝ) + b + N ≠ 0 by positivity] <;> ring
    rw [Finset.sum_range_succ, mul_add, add_assoc, step]
    exact ih

theorem dnCh_even_gram {b : ℝ} (hb : 0 < b) {i N : ℕ} (hi : i < N) (j : ℕ) :
    (∑ m ∈ Finset.range N, (b + 2*(m : ℝ)) * dnChEntry b i m * dnChEntry b j m) =
      1 / ((i : ℝ) + j + b) := by
  have H := dnCh_resolution hb i j N
  rw [dnChProduct_zero hi, zero_mul, add_zero] at H
  exact (eq_div_iff (by positivity : (i : ℝ) + j + b ≠ 0)).2 (by linarith only [H])

theorem dnCh_analysis (b : ℝ) (hb : 0 < b) (N : ℕ) (v : ℕ → ℝ) (i : ℕ) (hi : i < N) :
    (∑ j ∈ Finset.range N, v j / ((i : ℝ) + j + b)) =
      ∑ m ∈ Finset.range N, dnChEntry b i m * ((b + 2*(m : ℝ)) *
        ∑ j ∈ Finset.range N, dnChEntry b j m * v j) := by
  calc
    _ = ∑ j ∈ Finset.range N, ∑ m ∈ Finset.range N,
        v j * ((b + 2*(m : ℝ)) * dnChEntry b i m * dnChEntry b j m) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [← Finset.mul_sum, dnCh_even_gram hb hi j]
      ring
    _ = ∑ m ∈ Finset.range N, ∑ j ∈ Finset.range N,
        v j * ((b + 2*(m : ℝ)) * dnChEntry b i m * dnChEntry b j m) := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro m _
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun j _ => by ring)

theorem dnCh_rows_injective {b : ℝ} (hb : 0 < b) {N : ℕ} (f : ℕ → ℝ)
    (h : ∀ i < N, (∑ m ∈ Finset.range N, dnChEntry b i m * f m) = 0) :
    ∀ i < N, f i = 0 := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    have hd : (∑ m ∈ Finset.range N, dnChEntry b i m * f m) =
        dnChEntry b i i * f i := by
      apply Finset.sum_eq_single i
      · intro m hm hmi
        rcases lt_or_gt_of_ne hmi with hlt | hgt
        · rw [ih m hlt (Finset.mem_range.mp hm), mul_zero]
        · simp [dnChEntry, dnChProduct_zero hgt]
      · exact fun hn => False.elim (hn (Finset.mem_range.mpr hi))
    exact (mul_eq_zero.mp (hd.symm.trans (h i hi))).resolve_left (dnChEntry_diag_pos hb i).ne'

theorem dnCh_inverse_energy {b : ℝ} (hb : 0 < b) (N : ℕ) (v y R : ℕ → ℝ)
    (hG : ∀ i < N, (∑ j ∈ Finset.range N, v j / ((i : ℝ) + j + b)) = 2 * y i)
    (hR : ∀ i < N, (∑ m ∈ Finset.range N,
      dnChEntry b i m * ((b + 2*(m : ℝ)) * R m)) = 2 * y i) :
    2 * (∑ i ∈ Finset.range N, v i * y i) =
      ∑ m ∈ Finset.range N, (b + 2*(m : ℝ)) * (R m)^2 := by
  let B (m : ℕ) := ∑ j ∈ Finset.range N, dnChEntry b j m * v j
  have hB (m : ℕ) (hm : m < N) : B m = R m := by
    have H := dnCh_rows_injective hb (N := N)
      (fun k => (b + 2*(k : ℝ)) * (B k - R k)) (by
        intro i hi
        simp only [mul_sub, Finset.sum_sub_distrib]
        rw [← dnCh_analysis b hb N v i hi, hG i hi, hR i hi, sub_self]) m hm
    exact sub_eq_zero.mp ((mul_eq_zero.mp H).resolve_left (by positivity))
  calc
    _ = ∑ i ∈ Finset.range N, ∑ m ∈ Finset.range N,
        (dnChEntry b i m * v i) * ((b + 2*(m : ℝ)) * R m) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [show 2 * (v i * y i) = v i * (2 * y i) by ring,
        ← hR i (Finset.mem_range.mp hi), Finset.mul_sum]
      exact Finset.sum_congr rfl (fun m _ => by ring)
    _ = ∑ m ∈ Finset.range N, ∑ i ∈ Finset.range N,
        (dnChEntry b i m * v i) * ((b + 2*(m : ℝ)) * R m) := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro m hm
      rw [← Finset.sum_mul]
      change B m * _ = _
      rw [hB m (Finset.mem_range.mp hm)]
      ring
```
