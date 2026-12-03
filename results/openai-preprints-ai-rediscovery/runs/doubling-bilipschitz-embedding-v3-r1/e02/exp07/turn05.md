```lean
open scoped BigOperators

noncomputable def gaussColorMass {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    (c : ι → κ) (w : ι → ℝ) (j : κ) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i => c i = j), w i

section
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

private theorem gauss_mass_nonneg (c : ι → κ) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (j : κ) :
    0 ≤ gaussColorMass c w j := Finset.sum_nonneg fun i _ => hw i

private theorem gauss_mass_on (c : ι → κ) (w : ι → ℝ) (A : Finset κ) :
    ∑ j ∈ A, gaussColorMass c w j = ∑ i, if c i ∈ A then w i else 0 := by
  simp only [gaussColorMass, Finset.sum_filter]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => by simp

private theorem gauss_merge (s : Finset ι) (u v : ι → ℝ) :
    (Real.sqrt (∑ i ∈ s, (u i)^2) - Real.sqrt (∑ i ∈ s, (v i)^2))^2 ≤
      ∑ i ∈ s, (u i-v i)^2 := by
  have hu : 0 ≤ ∑ i ∈ s, (u i)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hv : 0 ≤ ∑ i ∈ s, (v i)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have cs := Finset.sum_mul_sq_le_sq_mul_sq s u v
  have prod : (Real.sqrt (∑ i ∈ s, (u i)^2) * Real.sqrt (∑ i ∈ s, (v i)^2))^2 =
      (∑ i ∈ s, (u i)^2) * ∑ i ∈ s, (v i)^2 := by
    rw [mul_pow, Real.sq_sqrt hu, Real.sq_sqrt hv]
  have dot : ∑ i ∈ s, u i*v i ≤
      Real.sqrt (∑ i ∈ s, (u i)^2) * Real.sqrt (∑ i ∈ s, (v i)^2) := by
    by_contra! hh
    have hh' := mul_self_lt_mul_self (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hh
    nlinarith only [hh', prod, cs]
  have ss : ∑ i ∈ s, (u i-v i)^2 =
      (∑ i ∈ s, (u i)^2) + (∑ i ∈ s, (v i)^2) - 2 * ∑ i ∈ s, u i*v i := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  nlinarith only [ss, dot, Real.sq_sqrt hu, Real.sq_sqrt hv]

theorem gauss_merge_all (c : ι → κ) (w v : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hv : ∀ i, 0 ≤ v i) :
    ∑ j, (Real.sqrt (gaussColorMass c w j) - Real.sqrt (gaussColorMass c v j))^2 ≤
      ∑ i, (Real.sqrt (w i) - Real.sqrt (v i))^2 := by
  calc
    _ ≤ ∑ j, ∑ i ∈ Finset.univ.filter (fun i => c i = j),
        (Real.sqrt (w i) - Real.sqrt (v i))^2 := by
      apply Finset.sum_le_sum
      intro j _
      simpa only [gaussColorMass, Real.sq_sqrt (hw _), Real.sq_sqrt (hv _)] using
        gauss_merge (Finset.univ.filter (fun i => c i = j))
          (fun i => Real.sqrt (w i)) (fun i => Real.sqrt (v i))
    _ = _ := Finset.sum_fiberwise _ _ _

noncomputable def gaussColorF (α : ℝ) (c : ι → κ) (w : ι → ℝ) : EuclideanSpace ℝ κ :=
  WithLp.toLp 2 (fun j => 2 * Real.sqrt α * Real.sqrt (gaussColorMass c w j))

private theorem gauss_vec_dist (f g : κ → ℝ) :
    dist (WithLp.toLp 2 f : EuclideanSpace ℝ κ) (WithLp.toLp 2 g)^2 =
      ∑ j, (f j-g j)^2 := by
  rw [dist_eq_norm]
  let z : EuclideanSpace ℝ κ := WithLp.toLp 2 f - WithLp.toLp 2 g
  change ‖z‖^2 = _
  have hz : ‖z‖^2 = ∑ j, ‖z j‖^2 := by
    first
    | exact PiLp.norm_sq_eq_of_L2 z
    | exact EuclideanSpace.norm_sq_eq z
    | rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    | rw [PiLp.norm_eq_of_L2, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  rw [hz]
  apply Finset.sum_congr rfl
  intro j _
  have hcomp : z j = f j - g j := by
    first | rfl | solve | simp [z] | exact PiLp.sub_apply .. 
  rw [hcomp, Real.norm_eq_abs, sq_abs]

theorem gauss_color_dist_sq (α : ℝ) (hα : 0 ≤ α) (c : ι → κ) (w v : ι → ℝ) :
    dist (gaussColorF α c w) (gaussColorF α c v)^2 =
      (4*α) * ∑ j, (Real.sqrt (gaussColorMass c w j) - Real.sqrt (gaussColorMass c v j))^2 := by
  simp only [gaussColorF, gauss_vec_dist, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [← mul_sub, mul_pow, mul_pow, Real.sq_sqrt hα]
  ring

theorem gauss_colored_pay {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y Bx By : E) (α : ℝ) (hα : 0 ≤ α) (c : ι → κ) (w v : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hv : ∀ i, 0 ≤ v i)
    (hH : 4 * ∑ i, (Real.sqrt (w i) - Real.sqrt (v i))^2 ≤ inner ℝ (x-y) (Bx-By))
    (hB : α*‖Bx-By‖^2 ≤ inner ℝ (x-y) (Bx-By)) :
    ‖(x-α • Bx) - (y-α • By)‖^2 + dist (gaussColorF α c w) (gaussColorF α c v)^2 ≤
      ‖x-y‖^2 := by
  have eq : (x-α • Bx) - (y-α • By) = (x-y)-α • (Bx-By) := by rw [smul_sub]; abel
  have hc := gauss_merge_all c w v hw hv
  rw [eq, norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg hα, gauss_color_dist_sq α hα]
  nlinarith only [mul_le_mul_of_nonneg_left hc hα, mul_le_mul_of_nonneg_left hH hα,
    mul_le_mul_of_nonneg_left hB hα]

private theorem gauss_tail (w d : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (sel : ι → Prop)
    [DecidablePred sel] (h : ℝ) (hh : 0 < h) (far : ∀ i, sel i → h ≤ d i)
    (moment : ∑ i, w i * (d i)^2 ≤ h^2/16) :
    (∑ i, if sel i then w i else 0) ≤ 1/16 := by
  have H : (∑ i, if sel i then w i else 0)*h^2 ≤ ∑ i, w i*(d i)^2 := by
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    split_ifs with hi
    · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hh.le (far i hi) 2) (hw i)
    · simpa only [zero_mul] using mul_nonneg (hw i) (sq_nonneg (d i))
  by_contra! hf
  have := mul_lt_mul_of_pos_right hf (sq_pos_of_pos hh)
  linarith

private theorem gauss_color_gap (A : Finset κ) (u v : κ → ℝ)
    (hu : 15/16 ≤ ∑ j ∈ A, (u j)^2) (hv : (∑ j ∈ A, (v j)^2) ≤ 1/16) :
    1/4 ≤ ∑ j, (u j-v j)^2 := by
  have H : (∑ j ∈ A, (u j)^2) ≤
      ∑ j ∈ A, (2*(u j-v j)^2 + 2*(v j)^2) :=
    Finset.sum_le_sum fun j _ => by nlinarith [sq_nonneg (u j-2*v j)]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at H
  have sub : (∑ j ∈ A, (u j-v j)^2) ≤ ∑ j, (u j-v j)^2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A) (fun j _ _ => sq_nonneg _)
  linarith

theorem gauss_colored_band {E : Type*} [PseudoMetricSpace E] (p : ι → E) (x y : E)
    (h : ℝ) (hh : 0 < h) (lo : 3*h ≤ dist x y) (hi : dist x y ≤ 6*h)
    (c : ι → κ) (proper : ∀ i j, dist (p i) (p j) ≤ 8*h → c i = c j → i = j)
    (w v : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hv : ∀ i, 0 ≤ v i) (wsum : ∑ i, w i = 1)
    (mx : ∑ i, w i * dist (p i) x ^2 ≤ h^2/16)
    (my : ∑ i, v i * dist (p i) y ^2 ≤ h^2/16) (α : ℝ) (hα : 0 ≤ α) :
    Real.sqrt α ≤ dist (gaussColorF α c w) (gaussColorF α c v) := by
  classical
  let A := (Finset.univ.filter (fun i => dist (p i) x ≤ h)).image c
  have fx (i : ι) (hn : c i ∉ A) : h ≤ dist (p i) x := by
    by_contra! hf
    exact hn (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf.le⟩, rfl⟩)
  have fy (i : ι) (hin : c i ∈ A) : h ≤ dist (p i) y := by
    by_contra! hf
    obtain ⟨j, hj, hji⟩ := Finset.mem_image.mp hin
    have hjx : dist (p j) x ≤ h := (Finset.mem_filter.mp hj).2
    have close : dist (p j) (p i) ≤ 8*h := by
      have t := dist_triangle (p j) x (p i)
      have t' := dist_triangle x y (p i)
      rw [dist_comm y (p i)] at t'
      linarith
    have same := proper j i close hji
    subst j
    have t := dist_triangle x (p i) y
    rw [dist_comm x (p i)] at t
    linarith
  have tx := gauss_tail w (fun i => dist (p i) x) hw (fun i => c i ∉ A) h hh fx mx
  have ty := gauss_tail v (fun i => dist (p i) y) hv (fun i => c i ∈ A) h hh fy my
  have split : (∑ i, if c i ∈ A then w i else 0) + (∑ i, if c i ∉ A then w i else 0) = 1 := by
    rw [← Finset.sum_add_distrib, ← wsum]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hj : c i ∈ A <;> simp [hj]
  have uL : 15/16 ≤ ∑ j ∈ A, (Real.sqrt (gaussColorMass c w j))^2 := by
    simp only [Real.sq_sqrt (gauss_mass_nonneg c w hw _), gauss_mass_on]
    linarith
  have vU : (∑ j ∈ A, (Real.sqrt (gaussColorMass c v j))^2) ≤ 1/16 := by
    simpa only [Real.sq_sqrt (gauss_mass_nonneg c v hv _), gauss_mass_on] using ty
  have gap := gauss_color_gap A _ _ uL vU
  apply Real.sqrt_le_iff.mpr
  refine ⟨dist_nonneg, ?_⟩
  rw [gauss_color_dist_sq α hα]
  nlinarith only [mul_le_mul_of_nonneg_left gap hα]

theorem gauss_color_diam_sq (α : ℝ) (hα : 0 ≤ α) (c : ι → κ) (w v : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hv : ∀ i, 0 ≤ v i) (sw : ∑ i, w i = 1) (sv : ∑ i, v i = 1) :
    dist (gaussColorF α c w) (gaussColorF α c v)^2 ≤ 8*α := by
  have atom (i : ι) : (Real.sqrt (w i)-Real.sqrt (v i))^2 ≤ w i+v i := by
    nlinarith only [Real.sq_sqrt (hw i), Real.sq_sqrt (hv i),
      mul_nonneg (Real.sqrt_nonneg (w i)) (Real.sqrt_nonneg (v i))]
  have h := (gauss_merge_all c w v hw hv).trans (Finset.sum_le_sum fun i _ => atom i)
  rw [Finset.sum_add_distrib, sw, sv] at h
  rw [gauss_color_dist_sq α hα]
  nlinarith only [mul_le_mul_of_nonneg_left h hα]

end

theorem gauss_residual_drift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x y Bx By : E) (α L : ℝ) (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (hx : ‖Bx-x‖ ≤ L) (hy : ‖By-y‖ ≤ L) :
    ‖(x-α • Bx)-(y-α • By)‖ ≤ (1-α)*‖x-y‖ + α*(2*L) := by
  have eq : (x-α • Bx)-(y-α • By) =
      (1-α) • (x-y) - α • ((Bx-x)-(By-y)) := by
    simp only [sub_smul, one_smul, smul_sub]
    abel
  rw [eq]
  calc
    _ ≤ ‖(1-α) • (x-y)‖ + ‖α • ((Bx-x)-(By-y))‖ := norm_sub_le _ _
    _ ≤ _ := by
      simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hα1),
        abs_of_nonneg hα]
      have h := (norm_sub_le (Bx-x) (By-y)).trans (add_le_add hx hy)
      nlinarith only [mul_le_mul_of_nonneg_left h hα]

theorem gauss_fine_first_bound (r e : ℕ → ℝ) (m n : ℕ) (α ε δ : ℝ)
    (hα1 : α ≤ 1) (hε : 0 ≤ ε) (hr : ∀ i, 0 ≤ r i)
    (drift : ∀ i < m, r (i+1) ≤ (1-α)*r i + α*ε)
    (small : ∀ i < m, e i ≤ δ)
    (pay : ∀ i, r (i+1)^2 + e i ≤ r i^2) :
    (∑ i ∈ Finset.range (m+n), e i) ≤ (m : ℝ)*δ + ((1-α)^m*r 0 + ε)^2 := by
  have R : ∀ k ≤ m, r k ≤ (1-α)^k*r 0 + ε := by
    intro k
    induction k with
    | zero =>
      intro _
      simpa only [pow_zero, one_mul] using (show r 0 ≤ r 0 + ε by linarith)
    | succ k ih =>
      intro hk
      have s := drift k (by omega)
      have t := mul_le_mul_of_nonneg_left (ih (by omega)) (sub_nonneg.mpr hα1)
      rw [pow_succ]
      nlinarith only [s, t]
  have smallsum : (∑ i ∈ Finset.range m, e i) ≤ (m : ℝ)*δ := by
    calc
      _ ≤ ∑ _i ∈ Finset.range m, δ :=
        Finset.sum_le_sum fun i hi => small i (Finset.mem_range.mp hi)
      _ = _ := by simp [nsmul_eq_mul]
  have T (k : ℕ) : (∑ i ∈ Finset.range (m+k), e i) + (r (m+k))^2 ≤
      (∑ i ∈ Finset.range m, e i) + (r m)^2 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.add_succ, Finset.sum_range_succ]
      linarith only [ih, pay (m+k)]
  have K := pow_le_pow_left₀ (hr m) (R m le_rfl) 2
  linarith only [T n, K, smallsum, sq_nonneg (r (m+n))]
```
