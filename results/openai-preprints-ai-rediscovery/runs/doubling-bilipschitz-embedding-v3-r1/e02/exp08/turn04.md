```lean
noncomputable def parallelDisk_scale (n : ℕ) : ℝ := 4 / (2 : ℝ) ^ n

theorem parallelDisk_scale_pos (n : ℕ) : 0 < parallelDisk_scale n := by
  unfold parallelDisk_scale
  positivity

theorem parallelDisk_half (n : ℕ) :
    parallelDisk_scale (n+1) = parallelDisk_scale n / 2 := by
  simp only [parallelDisk_scale, pow_succ, div_div]

theorem parallelDisk_scale_anti : Antitone parallelDisk_scale := by
  apply antitone_nat_of_succ_le
  intro n
  rw [parallelDisk_half]
  linarith [parallelDisk_scale_pos n]

theorem parallelDisk_scale_small (d : ℝ) (hd : 0 < d) :
    ∃ n, parallelDisk_scale n ≤ d := by
  obtain ⟨n, hn⟩ := exists_nat_gt (4 / d)
  have hp (k : ℕ) : (k : ℝ) + 1 ≤ (2 : ℝ)^k := by
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [Nat.cast_succ, pow_succ]
      linarith [show 0 ≤ (k : ℝ) by positivity]
  refine ⟨n, (div_le_iff₀ (by positivity : 0 < (2 : ℝ)^n)).2 ?_⟩
  have h := (div_lt_iff₀ hd).mp hn
  calc
    4 ≤ (n : ℝ) * d := h.le
    _ ≤ (2 : ℝ)^n * d := mul_le_mul_of_nonneg_right (by linarith [hp n]) hd.le
    _ = _ := mul_comm ..

theorem parallelDisk_nearby {X : Type*} [MetricSpace X]
    (j : X → ℕ)
    (hcov : ∀ n (x : X), ∃ y, j y ≤ n ∧ dist x y < parallelDisk_scale n)
    (t : ℝ) (ht : 0 < t) (ht4 : t ≤ 4) (x : X) :
    ∃ y : X, t / 2 ≤ parallelDisk_scale (j y) ∧ dist y x < t := by
  classical
  have H := parallelDisk_scale_small t ht
  let n := Nat.find H
  have hn : parallelDisk_scale n ≤ t := Nat.find_spec H
  have hlo : t / 2 ≤ parallelDisk_scale n := by
    cases he : n with
    | zero =>
      change t / 2 ≤ 4 / (2 : ℝ)^0
      rw [pow_zero, div_one]
      linarith
    | succ k =>
      have hkn : k < Nat.find H := by change k < n; omega
      have hk : ¬ parallelDisk_scale k ≤ t := Nat.find_min H hkn
      rw [parallelDisk_half]
      linarith [lt_of_not_ge hk]
  obtain ⟨y, hj, hy⟩ := hcov n x
  refine ⟨y, hlo.trans (parallelDisk_scale_anti hj), ?_⟩
  rw [dist_comm]
  exact hy.trans_le hn

theorem parallelDisk_inset {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (v : V) {R t : ℝ} (ht : 0 < t) (htR : t ≤ R) (hv : ‖v‖ ≤ R) :
    ∃ w : V, dist w v ≤ t ∧ ∀ u : V, dist u w ≤ t → ‖u‖ ≤ R := by
  have hR : 0 < R := lt_of_lt_of_le ht htR
  let s := t / R
  have hs : 0 ≤ s := div_nonneg ht.le hR.le
  have hs1 : s ≤ 1 := (div_le_one hR).2 htR
  have hmul : s * R = t := div_mul_cancel₀ t hR.ne'
  refine ⟨(1-s) • v, ?_, ?_⟩
  · rw [dist_comm, dist_eq_norm]
    have he : v - (1-s) • v = s • v := by rw [sub_smul, one_smul]; abel
    rw [he, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs]
    exact (mul_le_mul_of_nonneg_left hv hs).trans hmul.le
  · intro u hu
    have h := dist_triangle u ((1-s) • v) (0 : V)
    simp only [dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr hs1)] at h
    have h' := mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr hs1)
    nlinarith only [h, hu, h', hmul]

theorem parallelDisk_ball {X V : Type*} [MetricSpace X]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (j : X → ℕ)
    (hcov : ∀ n (x : X), ∃ y, j y ≤ n ∧ dist x y < parallelDisk_scale n)
    (x : X) (v : V) (hv : ‖v‖ ≤ parallelDisk_scale (j x))
    (r : ℝ) (hr : 0 < r) (hr16 : r ≤ 16) :
    ∃ (y : X) (w : V), ∀ u : V, dist u w ≤ r/8 →
      ‖u‖ ≤ parallelDisk_scale (j y) ∧ dist y x + dist u v < r := by
  by_cases h : r/8 ≤ parallelDisk_scale (j x)
  · obtain ⟨w, hw, hin⟩ := parallelDisk_inset v (by linarith : 0 < r/8) h hv
    refine ⟨x, w, fun u hu => ⟨hin u hu, ?_⟩⟩
    rw [dist_self, zero_add]
    linarith [dist_triangle u w v]
  · obtain ⟨y, hy, hxy⟩ :=
      parallelDisk_nearby j hcov (r/4) (by linarith) (by linarith) x
    refine ⟨y, 0, ?_⟩
    intro u hu
    have hn : ‖u‖ ≤ r/8 := by simpa using hu
    constructor
    · linarith only [hn, hy]
    · have htri := dist_triangle u (0 : V) v
      simp only [dist_zero_right, dist_zero_left] at htri
      linarith
```
