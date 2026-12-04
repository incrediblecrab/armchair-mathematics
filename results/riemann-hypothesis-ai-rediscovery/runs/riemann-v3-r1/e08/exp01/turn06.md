```lean
noncomputable def nmShellKernel (m n : ℕ) : ℝ :=
  ((m : ℝ)^2 + (n : ℝ)^2 - 1)⁻¹

noncomputable def nmShellRatio (t n : ℕ) : ℝ :=
  ((n : ℝ)^2 - (t : ℝ)^2) * nmShellKernel t n

noncomputable def nmShellTaper (N j n : ℕ) : ℝ :=
  ∏ k ∈ Finset.range j, nmShellRatio (N+k) n

theorem nmShellDen_pos {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    0 < (m : ℝ)^2 + (n : ℝ)^2 - 1 := by
  have a : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have b : (1 : ℝ) ≤ n := by exact_mod_cast hn
  linarith only [show (1 : ℝ) ≤ (m : ℝ)^2 from one_le_pow₀ a,
    show (1 : ℝ) ≤ (n : ℝ)^2 from one_le_pow₀ b]

theorem nmShellKernel_pivot {t m n : ℕ} (ht : 1 ≤ t) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    nmShellKernel m n =
      (2*(t : ℝ)^2 - 1) * nmShellKernel t m * nmShellKernel t n +
      nmShellRatio t m * nmShellRatio t n * nmShellKernel m n := by
  unfold nmShellRatio nmShellKernel
  field_simp [(nmShellDen_pos hm hn).ne', (nmShellDen_pos ht hm).ne',
    (nmShellDen_pos ht hn).ne'] <;> ring

theorem nmShellKernel_split (N h m n : ℕ) (hN : 1 ≤ N) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    nmShellKernel m n =
      (∑ i : Fin h, (2*((N+i.val : ℕ) : ℝ)^2 - 1) *
        (nmShellTaper N i.val m * nmShellKernel (N+i.val) m) *
        (nmShellTaper N i.val n * nmShellKernel (N+i.val) n)) +
      nmShellTaper N h m * nmShellTaper N h n * nmShellKernel m n := by
  let c (k : ℕ) := 2*((N+k : ℕ) : ℝ)^2 - 1
  let f (k x : ℕ) := nmShellTaper N k x * nmShellKernel (N+k) x
  change nmShellKernel m n = (∑ i : Fin h, c i.val * f i.val m * f i.val n) + _
  induction h with
  | zero => simp [nmShellTaper]
  | succ j ih =>
    rw [Fin.sum_univ_castSucc]
    change _ = ((∑ i : Fin j, c i.val * f i.val m * f i.val n) + c j * f j m * f j n) +
      nmShellTaper N (j+1) m * nmShellTaper N (j+1) n * nmShellKernel m n
    have ht (x : ℕ) : nmShellTaper N (j+1) x =
        nmShellTaper N j x * nmShellRatio (N+j) x := Finset.prod_range_succ _ _
    simp only [ht]
    have H := nmShellKernel_pivot (t := N+j) (by omega) hm hn
    dsimp only [c, f] at ih ⊢
    linear_combination ih + (nmShellTaper N j m * nmShellTaper N j n) * H

theorem nmShellTaper_zero_at (N i j : ℕ) (hij : i < j) :
    nmShellTaper N j (N+i) = 0 := by
  unfold nmShellTaper
  apply Finset.prod_eq_zero (Finset.mem_range.mpr hij)
  simp [nmShellRatio]

theorem nmShell_pivot_feature_ne (N i : ℕ) (hN : 1 ≤ N) :
    nmShellTaper N i (N+i) * nmShellKernel (N+i) (N+i) ≠ 0 := by
  have hp (k l : ℕ) := nmShellDen_pos (m := N+k) (n := N+l) (by omega) (by omega)
  apply mul_ne_zero _ (inv_ne_zero (hp i i).ne')
  unfold nmShellTaper
  apply Finset.prod_ne_zero_iff.mpr
  intro k hk
  have hki : N+k < N+i := Nat.add_lt_add_left (Finset.mem_range.mp hk) N
  have hlt : ((N+k : ℕ) : ℝ) < ((N+i : ℕ) : ℝ) := by exact_mod_cast hki
  have hsum : 0 < ((N+i : ℕ) : ℝ) + ((N+k : ℕ) : ℝ) := by
    linarith [Nat.cast_nonneg (α := ℝ) (N+k)]
  apply mul_ne_zero _ (inv_ne_zero (hp k i).ne')
  exact ne_of_gt (by nlinarith only [mul_pos (sub_pos.mpr hlt) hsum])

theorem nmShell_projection_of_pivots {X : Type*} {h : ℕ}
    (K : X → X → ℝ) (s : Fin h → X) (f : Fin h → X → ℝ)
    (w : Fin h → ℝ) (d : X → ℝ)
    (hsym : ∀ m n, K m n = K n m)
    (hfac : ∀ m n, K m n = (∑ k, w k * f k m * f k n) + d m * d n * K m n)
    (hd : ∀ i, d (s i) = 0)
    (htri : ∀ i j : Fin h, j < i → f i (s j) = 0)
    (hdiag : ∀ i, f i (s i) ≠ 0) (hw : ∀ i, w i ≠ 0) :
    let A : Matrix (Fin h) (Fin h) ℝ := fun i j => K (s i) (s j)
    let B : Matrix (Fin h) X ℝ := fun i n => K (s i) n
    IsUnit A.det ∧ B.transpose * A⁻¹ * B =
      (fun m n => K m n - d m * d n * K m n : Matrix X X ℝ) := by
  classical
  let A : Matrix (Fin h) (Fin h) ℝ := fun i j => K (s i) (s j)
  let B : Matrix (Fin h) X ℝ := fun i n => K (s i) n
  let U : Matrix (Fin h) (Fin h) ℝ := fun i j => w i * f i (s j)
  let V : Matrix (Fin h) (Fin h) ℝ := fun i j => f i (s j)
  let L : Matrix (Fin h) X ℝ := fun i n => w i * f i n
  let F : Matrix (Fin h) X ℝ := f
  change IsUnit A.det ∧ B.transpose * A⁻¹ * B = _
  have unit_tri (T : Matrix (Fin h) (Fin h) ℝ)
      (hz : ∀ i j : Fin h, j < i → T i j = 0) (hn : ∀ i, T i i ≠ 0) :
      IsUnit T.det := by
    have he : T.det = ∏ i, T i i := by
      apply Matrix.det_of_upperTriangular
      intro i j hij
      exact hz i j hij
    rw [he, isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => hn i)
  have hU : IsUnit U.det := unit_tri U
    (fun i j hij => by simp [U, htri i j hij])
    (fun i => mul_ne_zero (hw i) (hdiag i))
  have hV : IsUnit V.det := unit_tri V htri hdiag
  have hA : U.transpose * V = A := by
    ext i j
    change (∑ k, w k * f k (s i) * f k (s j)) = K (s i) (s j)
    simpa only [hd, zero_mul, add_zero] using (hfac (s i) (s j)).symm
  have hB : U.transpose * F = B := by
    ext i n
    change (∑ k, w k * f k (s i) * f k n) = K (s i) n
    simpa only [hd, zero_mul, add_zero] using (hfac (s i) n).symm
  have hBt : L.transpose * V = B.transpose := by
    ext m i
    change (∑ k, w k * f k m * f k (s i)) = K (s i) m
    rw [hsym (s i) m]
    simpa only [hd, mul_zero, zero_mul, add_zero] using (hfac m (s i)).symm
  have hUV : IsUnit (U.transpose * V).det := by
    simpa only [Matrix.det_mul, Matrix.det_transpose] using hU.mul hV
  have hcancel : (U.transpose * V)⁻¹ * U.transpose = V⁻¹ := by
    calc
      _ = ((U.transpose * V)⁻¹ * U.transpose) * (V * V⁻¹) := by
        rw [Matrix.mul_nonsing_inv V hV, Matrix.mul_one]
      _ = ((U.transpose * V)⁻¹ * (U.transpose * V)) * V⁻¹ := by
        simp only [Matrix.mul_assoc]
      _ = _ := by rw [Matrix.nonsing_inv_mul _ hUV, Matrix.one_mul]
  refine ⟨hA ▸ hUV, ?_⟩
  calc
    B.transpose * A⁻¹ * B =
        (L.transpose * V) * (U.transpose * V)⁻¹ * (U.transpose * F) := by rw [hBt, hA, hB]
    _ = L.transpose * (V * (((U.transpose * V)⁻¹ * U.transpose) * F)) := by
      simp only [Matrix.mul_assoc]
    _ = L.transpose * F := by
      rw [hcancel, ← Matrix.mul_assoc V V⁻¹ F, Matrix.mul_nonsing_inv V hV, Matrix.one_mul]
    _ = _ := by
      ext m n
      change (∑ k, w k * f k m * f k n) = K m n - d m * d n * K m n
      exact eq_sub_of_add_eq (hfac m n).symm

theorem nmShell_projection {N h : ℕ} (hN : 1 ≤ N) (hh : h ≤ N) :
    let K : Matrix (Fin N) (Fin N) ℝ := fun m n => nmShellKernel (N+m.val) (N+n.val)
    let s : Fin h → Fin N := fun i => ⟨i.val, i.isLt.trans_le hh⟩
    let A : Matrix (Fin h) (Fin h) ℝ := fun i j => K (s i) (s j)
    let B : Matrix (Fin h) (Fin N) ℝ := fun i n => K (s i) n
    let d (m : Fin N) := nmShellTaper N h (N+m.val)
    IsUnit A.det ∧ B.transpose * A⁻¹ * B =
      (fun m n => K m n - d m * d n * K m n : Matrix (Fin N) (Fin N) ℝ) := by
  let K : Matrix (Fin N) (Fin N) ℝ := fun m n => nmShellKernel (N+m.val) (N+n.val)
  let s : Fin h → Fin N := fun i => ⟨i.val, i.isLt.trans_le hh⟩
  let f (i : Fin h) (n : Fin N) := nmShellTaper N i.val (N+n.val) *
    nmShellKernel (N+i.val) (N+n.val)
  let w (i : Fin h) := 2*((N+i.val : ℕ) : ℝ)^2 - 1
  let d (m : Fin N) := nmShellTaper N h (N+m.val)
  apply nmShell_projection_of_pivots K s f w d
  · intro m n
    dsimp only [K, nmShellKernel]
    rw [add_comm (((N+m.val : ℕ) : ℝ)^2) (((N+n.val : ℕ) : ℝ)^2)]
  · intro m n
    exact nmShellKernel_split N h (N+m.val) (N+n.val) hN (by omega) (by omega)
  · intro i
    exact nmShellTaper_zero_at N i.val h i.isLt
  · intro i j hij
    change nmShellTaper N i.val (N+j.val) * nmShellKernel (N+i.val) (N+j.val) = 0
    rw [nmShellTaper_zero_at N j.val i.val hij, zero_mul]
  · intro i
    exact nmShell_pivot_feature_ne N i.val hN
  · intro i
    dsimp only [w]
    exact ne_of_gt (by linarith only [nmShellDen_pos (m := N+i.val) (n := N+i.val)
      (by omega) (by omega)])
```
