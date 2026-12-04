```lean
theorem needle_four_cap_transfer {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (S T : Fin 4 → Set Ω)
    (hS : ∀ i, MeasurableSet (S i)) (hT : ∀ i, MeasurableSet (T i))
    (hd : Pairwise (fun i j => Disjoint (S i) (S j)))
    (he : ∀ i, μ (T i) = μ (S i)) :
    μ (⋃ i, S i)ᶜ ≤ μ (⋃ i, T i)ᶜ := by
  have H : μ (⋃ i, T i) ≤ μ (⋃ i, S i) := by
    calc
      _ ≤ ∑' i, μ (T i) := measure_iUnion_le _
      _ = ∑' i, μ (S i) := tsum_congr he
      _ = _ := (measure_iUnion hd hS).symm
  rw [measure_compl (MeasurableSet.iUnion hS) (measure_ne_top μ _),
    measure_compl (MeasurableSet.iUnion hT) (measure_ne_top μ _)]
  exact tsub_le_tsub_left H _

noncomputable def needleKernel (x : ℝ) : ℝ := 1 / Real.sqrt (1+x)

theorem needle_kernel_enclosure (x : ℝ) (hx : 0 ≤ x) :
    1-x/2 ≤ needleKernel x ∧ needleKernel x ≤ 1-x/2+3*x^2/8 := by
  let t := Real.sqrt (1+x)
  have ht : 1 ≤ t := by
    calc
      (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ _ := Real.sqrt_le_sqrt (by linarith)
  have hp : 0 < t := by linarith
  have hsq : t^2 = 1+x := Real.sq_sqrt (by linarith)
  have he : x = t^2-1 := by linarith
  change 1-x/2 ≤ 1/t ∧ 1/t ≤ 1-x/2+3*x^2/8
  rw [le_div_iff₀ hp, div_le_iff₀ hp, he]
  constructor
  · nlinarith only [mul_nonneg (sq_nonneg (t-1)) (by linarith : 0 ≤ t+2)]
  · nlinarith only [mul_nonneg (pow_nonneg (sub_nonneg.mpr ht) 3)
      (by positivity : 0 ≤ 3*t^2+9*t+8)]

theorem needle_radial_quartic (u : ℝ) (hu : 0 ≤ u) :
    needleKernel (u/2) - u^2/32 ≤ 1/(1+u/4) := by
  let d := 1+u/4
  let h := Real.sqrt (1+u/2)
  have hd : 1 ≤ d := by dsimp [d]; linarith
  have hh : 1 ≤ h := by
    calc
      (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ _ := Real.sqrt_le_sqrt (by linarith)
  have hs : h^2 = 1+u/2 := Real.sq_sqrt (by linarith)
  have hdp : 0 < d := by linarith
  have hhp : 0 < h := by linarith
  have hsum : 0 < d+h := by linarith
  have hid : (d-h)*(d+h) = u^2/16 := by dsimp [d]; nlinarith only [hs]
  have hden : 32 ≤ 16*d*h*(d+h) := by
    calc
      (32 : ℝ) = 16*1*1*(1+1) := by norm_num
      _ ≤ _ := by gcongr
  have heq : 1/h-1/d = u^2/(16*d*h*(d+h)) := by
    field_simp [hdp.ne', hhp.ne', hsum.ne']
    nlinarith only [hid]
  change 1/h-u^2/32 ≤ 1/d
  linarith only [heq, div_le_div_of_nonneg_left (sq_nonneg u) (by norm_num : (0:ℝ)<32) hden]

theorem needle_core_two_scale {m : ℕ} (a b X : Fin m → ℝ) (u : ℝ)
    (hu : 0 ≤ u) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hx : ∀ i, 0 ≤ X i) (hsmall : ∀ i, u*X i ≤ 1) (hm : ∑ i, a i = 1)
    (hcharge : 1/(1+u) ≤ ∑ i, (a i+b i)*needleKernel (4*u*X i)) :
    3/4 + 1/(4*(1+u)) + (∑ i, b i)/4 -
        (3/2)*u^2*(∑ i, a i*(X i)^2) ≤ ∑ i, (a i+b i)*needleKernel (u*X i) := by
  have atom (i : Fin m) :
      3/4*a i + b i/4 + ((a i+b i)*needleKernel (4*u*X i))/4
        - ((3/2)*u^2)*(a i*(X i)^2) ≤ (a i+b i)*needleKernel (u*X i) := by
    have H := needle_kernel_enclosure (u*X i) (mul_nonneg hu (hx i))
    have J := needle_kernel_enclosure (4*u*X i) (by have := hx i; positivity)
    have hcap : needleKernel (4*u*X i) ≤ 1 := by
      have hh : 1 ≤ Real.sqrt (1+4*u*X i) := by
        calc
          (1:ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
          _ ≤ _ := Real.sqrt_le_sqrt (by nlinarith only [mul_nonneg hu (hx i)])
      apply (div_le_iff₀ (lt_of_lt_of_le zero_lt_one hh)).2
      simpa using hh
    have hlo : 1/2 ≤ needleKernel (u*X i) := by linarith only [H.1, hsmall i]
    have hA : 3/4 + needleKernel (4*u*X i)/4 - 3/2*u^2*(X i)^2 ≤
        needleKernel (u*X i) := by nlinarith only [H.1,J.2]
    have hB : 1/4 + needleKernel (4*u*X i)/4 ≤ needleKernel (u*X i) := by
      linarith only [hcap,hlo]
    nlinarith only [mul_le_mul_of_nonneg_left hA (ha i), mul_le_mul_of_nonneg_left hB (hb i)]
  have H := Finset.sum_le_sum (s := Finset.univ) fun i _ => atom i
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.sum_div, hm, mul_one] at H
  have hid : 1/(4*(1+u)) = (1/(1+u))/4 := by
    field_simp [show 1+u ≠ 0 by linarith] <;> ring
  rw [hid]
  linarith only [H,hcharge]

theorem needle_radial_barrier (r : ℝ) (hr : 0 < r) (hr' : r < 1) :
    ∃ W X : ℝ, 1 < W ∧ 0 < X ∧
      (∀ q : ℝ, 0 ≤ q → 1/(1+q/4) ≤ W*needleKernel (q*X)) ∧
      W*needleKernel (4*r*X) = 1/(1+r) ∧
      W*needleKernel (4*r*X) < needleKernel (2*r) := by
  let D := 1-r^2
  let X := 1/(2*(1-r))
  have hD : 0 < D := by dsimp [D]; nlinarith only [mul_pos (sub_pos.mpr hr') (by linarith : 0 < 1+r)]
  have hX : 0 < X := by dsimp [X]; exact one_div_pos.mpr (mul_pos (by norm_num) (sub_pos.mpr hr'))
  have hDX : D*X = (1+r)/2 := by
    dsimp [D,X]
    field_simp [sub_ne_zero.mpr hr'.ne'] <;> ring
  have hs (q : ℝ) : (1+q/4)^2 - D*(1+q*X) = (q/4-r)^2 := by
    calc
      _ = (1+q/4)^2 - D - q*(D*X) := by ring
      _ = _ := by rw [hDX]; dsimp [D]; ring
  let W := 1 / Real.sqrt D
  have hW : 1 < W := by
    apply (lt_div_iff₀ (Real.sqrt_pos.mpr hD)).2
    have : D < 1 := by dsimp [D]; nlinarith only [sq_pos_of_pos hr]
    nlinarith only [this, Real.sq_sqrt hD.le, sq_nonneg (Real.sqrt D - 1)]
  have factor (q : ℝ) : W*needleKernel (q*X) = 1/Real.sqrt (D*(1+q*X)) := by
    rw [Real.sqrt_mul hD.le]
    dsimp [W,needleKernel]
    rw [one_div_mul_one_div]
  refine ⟨W, X, hW, hX, ?_, ?_⟩
  · intro q hq
    rw [factor]
    have hrad : 0 < D*(1+q*X) := by positivity
    apply one_div_le_one_div_of_le (Real.sqrt_pos.mpr hrad)
    calc
      _ ≤ Real.sqrt ((1+q/4)^2) := Real.sqrt_le_sqrt (by nlinarith only [hs q, sq_nonneg (q/4-r)])
      _ = _ := Real.sqrt_sq (by positivity)
  · have H : W*needleKernel (4*r*X) = 1/(1+r) := by
      rw [factor]
      have he : D*(1+4*r*X) = (1+r)^2 := by nlinarith only [hs (4*r)]
      rw [he, Real.sqrt_sq (by positivity)]
    refine ⟨H, ?_⟩
    rw [H]
    unfold needleKernel
    apply one_div_lt_one_div_of_lt (Real.sqrt_pos.mpr (by positivity))
    nlinarith only [Real.sq_sqrt (by positivity : 0 ≤ 1+2*r),
      sq_pos_of_pos hr, Real.sqrt_nonneg (1+2*r),
      mul_nonneg (by positivity : 0 ≤ 1+r+Real.sqrt (1+2*r))
        (show 0 ≤ (0:ℝ) by rfl)]
```
