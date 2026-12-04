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
    have hi : 1 ≤ N+i.val := by omega
    have H := nmShellDen_pos hi hi
    dsimp only [w]
    exact ne_of_gt (by linarith only [H])

theorem nmShell_ratio_bound {N t n : ℕ} (hN : 1 ≤ N)
    (ht : t ∈ Finset.Ico N (2*N)) (hn : n ∈ Finset.Ico N (2*N)) :
    |nmShellRatio t n| ≤ 3/5 := by
  obtain ⟨htl, htu⟩ := Finset.mem_Ico.mp ht
  obtain ⟨hnl, hnu⟩ := Finset.mem_Ico.mp hn
  have side (a b : ℕ) (hb : 1 ≤ b) (hab : a < 2*b) :
      2*(a : ℝ)^2 + 3 ≤ 8*(b : ℝ)^2 := by
    have h : (a : ℝ) + 1 ≤ 2*(b : ℝ) := by
      exact_mod_cast (show a + 1 ≤ 2*b by omega)
    have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
    have hs := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) a)
      (show (a : ℝ) ≤ 2*(b : ℝ)-1 by linarith) 2
    nlinarith only [hs, hb']
  have hd := nmShellDen_pos (hN.trans htl) (hN.trans hnl)
  rw [nmShellRatio, nmShellKernel, ← div_eq_mul_inv, abs_div, abs_of_pos hd,
    div_le_iff₀ hd, abs_le]
  constructor <;> linarith only [side n t (hN.trans htl) (by omega),
    side t n (hN.trans hnl) (by omega)]

theorem nmShellTaper_bound {N n : ℕ} (hN : 1 ≤ N)
    (hn : n ∈ Finset.Ico N (2*N)) (j : ℕ) (hj : j ≤ N) :
    |nmShellTaper N j n| ≤ (3/5 : ℝ)^j := by
  induction j with
  | zero => simp [nmShellTaper]
  | succ j ih =>
    have ht : N+j ∈ Finset.Ico N (2*N) := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    rw [nmShellTaper, Finset.prod_range_succ, abs_mul, pow_succ]
    exact mul_le_mul (ih (by omega)) (nmShell_ratio_bound hN ht hn)
      (abs_nonneg _) (pow_nonneg (by norm_num : (0 : ℝ) ≤ 3/5) j)

noncomputable def nmShellQuad {p : ℕ} (M : Matrix (Fin p) (Fin p) ℝ) (u : Fin p → ℝ) : ℝ :=
  ∑ m, ∑ n, u m * u n * M m n

theorem nmShell_quad_factor {p q : ℕ} (A : Matrix (Fin q) (Fin q) ℝ)
    (B : Matrix (Fin q) (Fin p) ℝ) (v : Fin p → ℝ) :
    nmShellQuad A (fun i => ∑ n, B i n * v n) = nmShellQuad (B.transpose * A * B) v := by
  let col {l : ℕ} (u : Fin l → ℝ) : Matrix (Fin l) Unit ℝ := fun i _ => u i
  have evalQ {l : ℕ} (M : Matrix (Fin l) (Fin l) ℝ) (u : Fin l → ℝ) :
      ((col u).transpose * M * col u) () () = nmShellQuad M u := by
    change (∑ j, (∑ i, u i * M i j) * u j) = ∑ i, ∑ j, u i * u j * M i j
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))
  let b (i : Fin q) := ∑ n, B i n * v n
  have hf : col b = B * col v := rfl
  have ht : (col b).transpose = (col v).transpose * B.transpose := by
    ext i j
    change (∑ k, B j k * v k) = ∑ k, v k * B j k
    exact Finset.sum_congr rfl (fun k _ => mul_comm _ _)
  change nmShellQuad A b = _
  rw [← evalQ A b, ← evalQ (B.transpose * A * B) v, ht, hf]
  simp only [Matrix.mul_assoc]

theorem nmShell_gram_nonneg {p h : ℕ} (u : Fin p → ℝ) (w : Fin h → ℝ)
    (f : Fin h → Fin p → ℝ) (hw : ∀ i, 0 ≤ w i) :
    0 ≤ nmShellQuad (fun m n => ∑ i, w i * f i m * f i n) u := by
  let a (m n : Fin p) (i : Fin h) := (w i * (u m * f i m)) * (u n * f i n)
  have he (m n : Fin p) : u m * u n * (∑ i, w i * f i m * f i n) = ∑ i, a m n i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by dsimp only [a]; ring)
  unfold nmShellQuad
  simp_rw [he]
  have hs (m : Fin p) : (∑ n, ∑ i, a m n i) = ∑ i, ∑ n, a m n i := Finset.sum_comm
  simp_rw [hs]
  rw [Finset.sum_comm]
  apply Finset.sum_nonneg
  intro i _
  have hx : (∑ m, ∑ n, a m n i) = w i * (∑ m, u m * f i m)^2 := by
    dsimp only [a]
    simp only [← Finset.mul_sum, ← Finset.sum_mul, pow_two] <;> ring
  rw [hx]
  exact mul_nonneg (hw i) (sq_nonneg _)

theorem nmShell_matrix_compression_error {N h : ℕ} (hN : 1 ≤ N) (hh : h ≤ N)
    (v : Fin N → ℝ) (hv : ∀ n, |v n| ≤ 1) :
    let K : Matrix (Fin N) (Fin N) ℝ := fun m n => nmShellKernel (N+m.val) (N+n.val)
    let s : Fin h → Fin N := fun i => ⟨i.val, i.isLt.trans_le hh⟩
    let A : Matrix (Fin h) (Fin h) ℝ := fun i j => K (s i) (s j)
    let b (i : Fin h) := ∑ n, K (s i) n * v n
    0 ≤ nmShellQuad K v - nmShellQuad A⁻¹ b ∧
      nmShellQuad K v - nmShellQuad A⁻¹ b ≤ (3/5 : ℝ)^(2*h) := by
  let z (m : Fin N) := N+m.val
  let K : Matrix (Fin N) (Fin N) ℝ := fun m n => nmShellKernel (z m) (z n)
  let s : Fin h → Fin N := fun i => ⟨i.val, i.isLt.trans_le hh⟩
  let A : Matrix (Fin h) (Fin h) ℝ := fun i j => K (s i) (s j)
  let B : Matrix (Fin h) (Fin N) ℝ := fun i n => K (s i) n
  let b (i : Fin h) := ∑ n, B i n * v n
  let d (m : Fin N) := nmShellTaper N h (z m)
  let u (m : Fin N) := v m * d m
  have hmem (m : Fin N) : z m ∈ Finset.Ico N (2*N) := by
    have H := m.isLt
    dsimp only [z]
    exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  have hz (m : Fin N) : 1 ≤ z m := hN.trans (Finset.mem_Ico.mp (hmem m)).1
  have hproj := (nmShell_projection hN hh).2
  change B.transpose * A⁻¹ * B = (fun m n => K m n - d m * d n * K m n) at hproj
  have hre : nmShellQuad K v - nmShellQuad A⁻¹ b = nmShellQuad K u := by
    have hc := nmShell_quad_factor A⁻¹ B v
    change nmShellQuad A⁻¹ b = nmShellQuad (B.transpose * A⁻¹ * B) v at hc
    rw [hc, hproj]
    unfold nmShellQuad
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro m _
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro n _
    dsimp only [u]
    ring
  change 0 ≤ nmShellQuad K v - nmShellQuad A⁻¹ b ∧
    nmShellQuad K v - nmShellQuad A⁻¹ b ≤ _
  rw [hre]
  constructor
  · let f (i m : Fin N) := nmShellTaper N i.val (z m) * nmShellKernel (z i) (z m)
    let w (i : Fin N) := 2*(z i : ℝ)^2 - 1
    have hex : K = (fun m n => ∑ i, w i * f i m * f i n) := by
      funext m n
      have H := nmShellKernel_split N N (z m) (z n) hN (hz m) (hz n)
      simpa only [K, f, w, z, nmShellTaper_zero_at N m.val N m.isLt, zero_mul, add_zero] using H
    rw [hex]
    apply nmShell_gram_nonneg
    intro i
    dsimp only [w]
    linarith only [nmShellDen_pos (hz i) (hz i)]
  · let a : ℝ := (3/5)^h
    have ha : 0 ≤ a := pow_nonneg (by norm_num : (0 : ℝ) ≤ 3/5) h
    have hu (m : Fin N) : |u m| ≤ a := by
      change |v m * d m| ≤ a
      rw [abs_mul]
      simpa only [one_mul] using mul_le_mul (hv m) (nmShellTaper_bound hN (hmem m) h hh)
        (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
    have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hpos : 0 < (N : ℝ) := by linarith
    have lower (m : Fin N) : (N : ℝ) ≤ z m := by exact_mod_cast (Finset.mem_Ico.mp (hmem m)).1
    have term (m n : Fin N) : u m * u n * K m n ≤ a^2 / (N : ℝ)^2 := by
      have hd : (N : ℝ)^2 ≤ (z m : ℝ)^2 + (z n : ℝ)^2 - 1 := by
        linarith only [pow_le_pow_left₀ hpos.le (lower m) 2,
          show (1 : ℝ) ≤ (z n : ℝ)^2 from one_le_pow₀ (hN'.trans (lower n))]
      have hp : u m * u n ≤ a^2 := calc
        _ ≤ |u m * u n| := le_abs_self _
        _ = |u m| * |u n| := abs_mul _ _
        _ ≤ a*a := mul_le_mul (hu m) (hu n) (abs_nonneg _) ha
        _ = _ := (pow_two _).symm
      exact (div_le_div_of_nonneg_right hp ((sq_nonneg _).trans hd)).trans
        (div_le_div_of_nonneg_left (sq_nonneg a) (pow_pos hpos 2) hd)
    calc
      nmShellQuad K u ≤ ∑ _m : Fin N, ∑ _n : Fin N, a^2 / (N : ℝ)^2 :=
        Finset.sum_le_sum (fun m _ => Finset.sum_le_sum (fun n _ => term m n))
      _ = a^2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hpos.ne'] <;> ring
      _ = _ := by dsimp only [a]; rw [← pow_mul, Nat.mul_comm h 2]

theorem nmShell_dyadic_decay (h : ℕ) : (3/5 : ℝ)^(2*h) ≤ 1 / ((2^h : ℕ) : ℝ) := by
  simpa only [pow_mul, div_pow, one_pow, Nat.cast_pow, Nat.cast_ofNat] using
    pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ (3/5)^2)
      (by norm_num : (3/5 : ℝ)^2 ≤ 1/2) h
```
