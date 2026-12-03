```lean
abbrev CutPlane := Fin 2 → ℝ

noncomputable def cutMatrix (a b c d : ℝ) : CutPlane →ₗ[ℝ] CutPlane :=
  Matrix.toLin' !![a, b; c, d]

theorem cutMatrix_det (a b c d : ℝ) :
    LinearMap.det (cutMatrix a b c d) = a*d-b*c := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := !![a, b; c, d]
  change LinearMap.det (Matrix.toLin' M) = _
  calc
    _ = M.det := by simp
    _ = _ := by simp [M, Matrix.det_fin_two]

theorem cutMatrix_apply (a b c d : ℝ) (w : CutPlane) :
    cutMatrix a b c d w = ![a*w 0+b*w 1, c*w 0+d*w 1] := by
  ext i
  fin_cases i <;> simp [cutMatrix, Matrix.toLin'_apply, Matrix.mulVec,
    dotProduct, Fin.sum_univ_succ]

noncomputable def cutSheet (k h : ℝ) : Set CutPlane :=
  {w | |w 1| ≤ k+w 0 ∧ |h*w 0-w 1| ≤ k-w 0}

theorem cutSheet_budget {k h : ℝ} {m : ℕ} (p q : Fin m → ℝ)
    (X Y : Set CutPlane) (T : Fin m → Set CutPlane)
    (hn : ∀ i, p i + q i - h ≠ 0)
    (hc : ∀ z x y : ℝ, |x| ≤ k+z → |y| ≤ k-z →
      ![z,x] ∈ X ∨ ![z,y] ∈ Y ∨ ∃ i, ![x-p i*z,y-q i*z] ∈ T i) :
    volume (cutSheet k h) ≤ volume X + volume Y +
      ∑ i, ENNReal.ofReal |(p i + q i - h)⁻¹| * volume (T i) := by
  let G := cutMatrix 1 0 h (-1)
  let L (i : Fin m) := cutMatrix (-(p i)) 1 (h-q i) (-1)
  have hg : LinearMap.det G = -1 := by simp [G, cutMatrix_det]
  have hl (i : Fin m) : LinearMap.det (L i) = p i + q i - h := by
    simp only [L, cutMatrix_det]
    ring
  have hs : cutSheet k h ⊆ (X ∪ G ⁻¹' Y) ∪ ⋃ i, L i ⁻¹' T i := by
    intro w hw
    obtain ⟨hx,hy⟩ := hw
    rcases hc (w 0) (w 1) (h*w 0-w 1) hx hy with H | H | ⟨i,H⟩
    · left; left
      have he : ![w 0,w 1] = w := by ext j; fin_cases j <;> rfl
      rwa [he] at H
    · left; right
      change G w ∈ Y
      simpa [G,cutMatrix_apply,sub_eq_add_neg] using H
    · right
      apply Set.mem_iUnion.mpr
      refine ⟨i, ?_⟩
      change L i w ∈ T i
      rw [show L i w = ![w 1-p i*w 0,h*w 0-w 1-q i*w 0] by
        rw [show L i = cutMatrix (-(p i)) 1 (h-q i) (-1) from rfl, cutMatrix_apply]
        congr 1 <;> ring]
      exact H
  have hG : volume (G ⁻¹' Y) = volume Y := by
    rw [Measure.addHaar_preimage_linearMap volume (hg ▸ (by norm_num : (-1:ℝ) ≠ 0)), hg]
    simp
  have hL (i : Fin m) : volume (L i ⁻¹' T i) =
      ENNReal.ofReal |(p i + q i - h)⁻¹| * volume (T i) := by
    rw [Measure.addHaar_preimage_linearMap volume ((hl i) ▸ hn i), hl]
  calc
    _ ≤ _ := measure_mono hs
    _ ≤ volume (X ∪ G ⁻¹' Y) + volume (⋃ i, L i ⁻¹' T i) := measure_union_le _ _
    _ ≤ (volume X + volume (G ⁻¹' Y)) + ∑ i, volume (L i ⁻¹' T i) := by
      exact add_le_add (measure_union_le _ _)
        (by simpa only [tsum_fintype] using
          (measure_iUnion_le (μ := volume) (fun i => L i ⁻¹' T i)))
    _ = _ := by simp only [hG,hL]

theorem cutSheet_volume {k h : ℝ} (hk : 0 ≤ k) (hh : |h| ≤ 2) :
    volume (cutSheet k h) = ENNReal.ofReal (2*k^2) := by
  let D : Set CutPlane := {w | |w 1| ≤ k+w 0 ∧ |w 1| ≤ k-w 0}
  let H : Set CutPlane := {w | 0 ≤ w 0}
  let G := cutMatrix 1 0 (-h) 1
  have G₀ (w : CutPlane) : G w 0 = w 0 := by simp [G, cutMatrix_apply]
  have G₁ (w : CutPlane) : G w 1 = w 1 - h*w 0 := by
    simp [G,cutMatrix_apply]; ring
  have hdet : LinearMap.det G = 1 := by simp [G,cutMatrix_det]
  have hpos (x z : ℝ) (hz : 0 ≤ z) (hu : |h*z-x| ≤ k-z) : |x| ≤ k+z := by
    have Hx : |x| ≤ |h*z| + |h*z-x| := by
      calc
        |x| = |h*z-(h*z-x)| := by rw [sub_sub_cancel]
        _ ≤ _ := abs_sub _ _
    rw [abs_mul, abs_of_nonneg hz] at Hx
    linarith only [Hx,hu,mul_le_mul_of_nonneg_right hh hz]
  have hneg (x z : ℝ) (hz : z ≤ 0) (hu : |x| ≤ k+z) : |h*z-x| ≤ k-z := by
    have Hx := abs_sub (h*z) x
    rw [abs_mul,abs_of_nonpos hz] at Hx
    linarith only [Hx,hu,mul_le_mul_of_nonneg_right hh (neg_nonneg.mpr hz)]
  have he₁ : cutSheet k h ∩ H = G ⁻¹' (D ∩ H) := by
    ext w
    change ((|w 1| ≤ k+w 0 ∧ |h*w 0-w 1| ≤ k-w 0) ∧ 0 ≤ w 0) ↔
      ((|G w 1| ≤ k+G w 0 ∧ |G w 1| ≤ k-G w 0) ∧ 0 ≤ G w 0)
    rw [G₀,G₁,abs_sub_comm (w 1) (h*w 0)]
    constructor
    · rintro ⟨⟨_,hu⟩,hz⟩
      exact ⟨⟨by linarith,hu⟩,hz⟩
    · rintro ⟨⟨_,hu⟩,hz⟩
      exact ⟨⟨hpos _ _ hz hu,hu⟩,hz⟩
  have he₂ : cutSheet k h \ H = D \ H := by
    ext w
    change ((|w 1| ≤ k+w 0 ∧ |h*w 0-w 1| ≤ k-w 0) ∧ ¬0 ≤ w 0) ↔
      ((|w 1| ≤ k+w 0 ∧ |w 1| ≤ k-w 0) ∧ ¬0 ≤ w 0)
    constructor
    · rintro ⟨⟨hu,_⟩,hz⟩
      exact ⟨⟨hu, by linarith⟩,hz⟩
    · rintro ⟨⟨hu,_⟩,hz⟩
      exact ⟨⟨hu,hneg _ _ (le_of_not_ge hz) hu⟩,hz⟩
  have hmH : MeasurableSet H := (isClosed_le continuous_const (continuous_apply 0)).measurableSet
  have he : volume (cutSheet k h) = volume D := by
    rw [← measure_inter_add_sdiff (cutSheet k h) hmH, he₁, he₂,
      Measure.addHaar_preimage_linearMap volume (show LinearMap.det G ≠ 0 by rw [hdet]; norm_num),
      hdet]
    simpa using (measure_inter_add_sdiff (μ := volume) D hmH)
  let M := cutMatrix 1 1 1 (-1)
  let Q : Set CutPlane := univ.pi (fun _ => Icc (-k) k)
  have heD : D = M ⁻¹' Q := by
    ext w
    change (|w 1| ≤ k+w 0 ∧ |w 1| ≤ k-w 0) ↔
      ∀ i ∈ (univ : Set (Fin 2)), M w i ∈ Icc (-k) k
    simp only [abs_le]
    constructor
    · rintro ⟨⟨a,b⟩,⟨c,d⟩⟩ i _
      fin_cases i <;> simp [M, cutMatrix_apply, Set.mem_Icc] <;> constructor <;> linarith
    · intro hw
      have ha := hw 0 (mem_univ _)
      have hb := hw 1 (mem_univ _)
      simp [M,cutMatrix_apply,Set.mem_Icc] at ha hb
      obtain ⟨a,b⟩ := ha
      obtain ⟨c,d⟩ := hb
      exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩
  have hM : LinearMap.det M = -2 := by norm_num [M,cutMatrix_det]
  have hQ : volume Q = ENNReal.ofReal (2*k) * ENNReal.ofReal (2*k) := by
    rw [volume_pi, Measure.pi_pi]
    simp [Real.volume_Icc,two_mul,pow_two]
  rw [he, heD, Measure.addHaar_preimage_linearMap volume
    (show LinearMap.det M ≠ 0 by rw [hM]; norm_num), hM, hQ,
    ← ENNReal.ofReal_mul (show 0 ≤ 2*k by positivity),
    ← ENNReal.ofReal_mul (abs_nonneg _)]
  congr 1
  norm_num <;> ring

private theorem cutSheet_average {m : ℕ} (S A : ENNReal)
    (v f g c : Fin m → ENNReal)
    (hf : S ≤ A + ∑ i, f i * v i) (hg : S ≤ A + ∑ i, g i * v i)
    (hc : ∀ i, ENNReal.ofReal (1/2) * f i + ENNReal.ofReal (1/2) * g i ≤ c i) :
    S ≤ A + ∑ i, c i * v i := by
  let a := ENNReal.ofReal (1/2)
  have ha : a+a=1 := by
    dsimp [a]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  have halve (x : ENNReal) : a*x+a*x=x := by rw [← add_mul,ha,one_mul]
  calc
    S = a*S+a*S := (halve _).symm
    _ ≤ a*(A+∑ i, f i*v i) + a*(A+∑ i, g i*v i) := by
      apply add_le_add
      · gcongr <;> exact hf
      · gcongr <;> exact hg
    _ = A + ∑ i, (a*f i+a*g i)*v i := by
      simp only [mul_add,Finset.mul_sum,← mul_assoc]
      rw [add_add_add_comm,halve,← Finset.sum_add_distrib]
      simp only [add_mul]
    _ ≤ _ := by
      apply add_le_add_left
      apply Finset.sum_le_sum
      intro i _
      gcongr <;> exact hc i

theorem cutSheet_two_sheet_price {k h : ℝ} {m : ℕ} (hk : 0 ≤ k) (hh : |h| ≤ 2)
    (p q : Fin m → ℝ) (X Y : Set CutPlane) (T : Fin m → Set CutPlane)
    (hn : ∀ i, p i + q i - h ≠ 0 ∧ p i + q i + h ≠ 0)
    (hp : ∀ i, (1/2)*|(p i+q i-h)⁻¹| + (1/2)*|(p i+q i+h)⁻¹| ≤
      (Real.sqrt (2+(p i)^2+(q i)^2))⁻¹)
    (hc : ∀ z x y : ℝ, |x| ≤ k+z → |y| ≤ k-z →
      ![z,x] ∈ X ∨ ![z,y] ∈ Y ∨ ∃ i, ![x-p i*z,y-q i*z] ∈ T i) :
    ENNReal.ofReal (2*k^2) ≤ volume X + volume Y +
      ∑ i, ENNReal.ofReal (Real.sqrt (2+(p i)^2+(q i)^2))⁻¹ * volume (T i) := by
  have H := cutSheet_budget (h := h) p q X Y T (fun i => (hn i).1) hc
  have J := cutSheet_budget (h := -h) p q X Y T
    (fun i => by simpa only [sub_neg_eq_add] using (hn i).2) hc
  rw [cutSheet_volume hk hh] at H
  rw [cutSheet_volume hk (by simpa only [abs_neg] using hh : |-h| ≤ 2)] at J
  simp only [sub_neg_eq_add] at J
  apply cutSheet_average _ _ _ _ _ _ H J
  intro i
  rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1/2),
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1/2),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (hp i)

private theorem cutSheet_price_test {a b R : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hr : 0 < R)
    (hc : (|a|+|b|)^2 * R ≤ (2*|a|*|b|)^2) :
    (1/2)*|a⁻¹| + (1/2)*|b⁻¹| ≤ (Real.sqrt R)⁻¹ := by
  have H : ((|a|+|b|)*Real.sqrt R)^2 ≤ (2*|a|*|b|)^2 := by
    rw [mul_pow, Real.sq_sqrt hr.le]
    exact hc
  have ht := Real.sqrt_le_sqrt H
  rw [Real.sqrt_sq (show 0 ≤ (|a|+|b|)*Real.sqrt R by positivity),
      Real.sqrt_sq (show 0 ≤ 2*|a|*|b| by positivity)] at ht
  have he (A B : ℝ) (hA : A ≠ 0) (hB : B ≠ 0) :
      (1/2)*A⁻¹ + (1/2)*B⁻¹ = ((A+B)/2)/(A*B) := by
    field_simp [hA,hB] <;> ring
  have ha' := abs_pos.mpr ha
  have hb' := abs_pos.mpr hb
  rw [abs_inv,abs_inv,he _ _ ha'.ne' hb'.ne', ← one_div (Real.sqrt R)]
  apply (div_le_div_iff₀ (mul_pos ha' hb') (Real.sqrt_pos.mpr hr)).2
  linarith only [ht]

theorem cutSheet_diagonal_band (t : ℝ) (ht : |t| ≤ 1/3 ∨ 2 ≤ |t|) :
    (t+t-7/4 ≠ 0 ∧ t+t+7/4 ≠ 0) ∧
    (1/2)*|(t+t-7/4)⁻¹| + (1/2)*|(t+t+7/4)⁻¹| ≤ (Real.sqrt (2+t^2+t^2))⁻¹ := by
  rcases ht with ht | ht
  · obtain ⟨hl,hu⟩ := abs_le.mp ht
    have H : t^2 ≤ 1/9 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hl)]
    have ha : t+t-7/4 < 0 := by linarith
    have hb : 0 < t+t+7/4 := by linarith
    refine ⟨⟨ha.ne,hb.ne'⟩, cutSheet_price_test ha.ne hb.ne' (by positivity) ?_⟩
    rw [abs_of_neg ha, abs_of_pos hb]
    nlinarith only [H,sq_nonneg (t^2-1/9)]
  · have H : 4 ≤ t^2 := by nlinarith only [ht,sq_nonneg (|t|-2),sq_abs t]
    rcases le_total 0 t with h | h
    · rw [abs_of_nonneg h] at ht
      have ha : 0 < t+t-7/4 := by linarith
      have hb : 0 < t+t+7/4 := by linarith
      refine ⟨⟨ha.ne',hb.ne'⟩, cutSheet_price_test ha.ne' hb.ne' (by positivity) ?_⟩
      rw [abs_of_pos ha, abs_of_pos hb]
      nlinarith only [H,sq_nonneg (t^2-4)]
    · rw [abs_of_nonpos h] at ht
      have ha : t+t-7/4 < 0 := by linarith
      have hb : t+t+7/4 < 0 := by linarith
      refine ⟨⟨ha.ne,hb.ne⟩, cutSheet_price_test ha.ne hb.ne (by positivity) ?_⟩
      rw [abs_of_neg ha, abs_of_neg hb]
      nlinarith only [H,sq_nonneg (t^2-4)]

theorem cutSheet_diagonal_menu {k : ℝ} {m : ℕ} (hk : 0 ≤ k)
    (t : Fin m → ℝ) (hv : ∀ i, |t i| ≤ 1/3 ∨ 2 ≤ |t i|)
    (X Y : Set CutPlane) (T : Fin m → Set CutPlane)
    (hc : ∀ z x y : ℝ, |x| ≤ k+z → |y| ≤ k-z →
      ![z,x] ∈ X ∨ ![z,y] ∈ Y ∨ ∃ i, ![x-t i*z,y-t i*z] ∈ T i) :
    ENNReal.ofReal (2*k^2) ≤ volume X + volume Y +
      ∑ i, ENNReal.ofReal (Real.sqrt (2+(t i)^2+(t i)^2))⁻¹ * volume (T i) :=
  cutSheet_two_sheet_price hk (h := 7/4) (by norm_num) t t X Y T
    (fun i => (cutSheet_diagonal_band _ (hv i)).1)
    (fun i => (cutSheet_diagonal_band _ (hv i)).2) hc
```
