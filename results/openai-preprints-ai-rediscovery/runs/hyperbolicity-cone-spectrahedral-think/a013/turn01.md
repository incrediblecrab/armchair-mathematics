```lean
open Set Filter
open scoped BigOperators

/-- On a multiaffine graph fiber, the marked and horizontal Gram matrices of
kernel vectors determine each other. The identities also hold at coincident
heights, for arbitrary vectors in the full kernel, even if its dimension jumps. -/
theorem markedFiber_kernel_gram {n : Type*} [Fintype n]
    (H A Z : Matrix n n ℝ) (hH : H.IsSymm) (hA : A.IsSymm) (hZ : Z.IsSymm)
    (a b c d lo hi : ℝ) (M : ℝ → Matrix n n ℝ)
    (hM : ∀ r, M r = (a + b*r) • (H + r • A) - (c + d*r) • Z)
    (hp : ∀ r ∈ Ioo lo hi, (M r).PosSemidef)
    {s t : ℝ} (hs : s ∈ Ioo lo hi) (ht : t ∈ Ioo lo hi)
    (v w : n → ℝ) (hv : (M s).mulVec v = 0) (hw : (M t).mulVec w = 0) :
    (a + b*s) * (a + b*t) * dotProduct v (A.mulVec w) =
        (a*d - b*c) * dotProduct v (Z.mulVec w) ∧
      ∀ r : ℝ, dotProduct v ((M r).mulVec w) =
        (r-s) * (r-t) * b * dotProduct v (A.mulVec w) := by
  classical
  let B (D : Matrix n n ℝ) (u y : n → ℝ) : ℝ := ∑ i, ∑ j, u i * D i j * y j
  have dotB (D : Matrix n n ℝ) (u y : n → ℝ) :
      dotProduct u (D.mulVec y) = B D u y := by
    simp [B, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
  have symB (D : Matrix n n ℝ) (hD : D.IsSymm) (u y : n → ℝ) :
      B D u y = B D y u := by
    unfold B
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    have he := congrFun (congrFun hD i) j
    change D j i = D i j at he
    rw [he]
    ring
  have polar (D : Matrix n n ℝ) (hD : D.IsSymm) (u y : n → ℝ) :
      B D (u+y) (u+y) = B D u u + B D y y + 2 * B D u y := by
    calc
      _ = (B D u u + B D y u) + (B D u y + B D y y) := by
        simp only [B, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib] <;> ring
      _ = _ := by rw [symB D hD y u]; ring
  have smulB (k : ℝ) (D : Matrix n n ℝ) (u y : n → ℝ) :
      B (k • D) u y = k * B D u y := by
    simp only [B, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have addB (D E : Matrix n n ℝ) (u y : n → ℝ) :
      B (D+E) u y = B D u y + B E u y := by
    simp [B, mul_add, add_mul, Finset.sum_add_distrib]
  have subB (D E : Matrix n n ℝ) (u y : n → ℝ) :
      B (D-E) u y = B D u y - B E u y := by
    simp [B, mul_sub, sub_mul, Finset.sum_sub_distrib]
  have expand (r : ℝ) (u y : n → ℝ) :
      B (M r) u y =
        (a+b*r) * (B H u y + r * B A u y) - (c+d*r) * B Z u y := by
    simp only [hM, subB, smulB, addB]
  have kerB (r : ℝ) (u y : n → ℝ) (hy : (M r).mulVec y = 0) :
      B (M r) u y = 0 := by
    rw [← dotB, hy]
    simp
  have es := kerB s w v hv
  rw [expand, symB H hH w v, symB A hA w v, symB Z hZ w v] at es
  have et := kerB t v w hw
  rw [expand] at et
  have slope : a * B A v w + b * B H v w - d * B Z v w +
      b * (s+t) * B A v w = 0 := by
    by_cases hst : s = t
    · subst t
      have diag (y : n → ℝ) (hy : (M s).mulVec y = 0) :
          a * B A y y + b * B H y y - d * B Z y y +
            b * (s+s) * B A y y = 0 := by
        let F : ℝ → ℝ := fun r =>
          (a+b*r) * (B H y y + r * B A y y) - (c+d*r) * B Z y y
        have hz : F s = 0 := (expand s y y).symm.trans (kerB s y y hy)
        have hmin : IsLocalMin F s := by
          filter_upwards [Ioo_mem_nhds hs.1 hs.2] with r hr
          change F s ≤ F r
          rw [hz]
          dsimp only [F]
          rw [← expand]
          change 0 ≤ glueQ (M r) y
          rw [glueQ_eq]
          exact (hp r hr).dotProduct_mulVec_nonneg y
        have hd : HasDerivAt F
            (b * (B H y y + s * B A y y) + (a+b*s) * B A y y - d * B Z y y) s := by
          unfold F
          convert ((((hasDerivAt_const s a).add ((hasDerivAt_id s).const_mul b)).mul
            ((hasDerivAt_const s (B H y y)).add ((hasDerivAt_id s).mul_const (B A y y)))).sub
            (((hasDerivAt_const s c).add ((hasDerivAt_id s).const_mul d)).mul_const
              (B Z y y))) using 1 <;> simp [id] <;> ring
        have hd0 : deriv F s = 0 := by
          first
          | exact hmin.deriv_eq_zero
          | exact hmin.isLocalExtr.deriv_eq_zero
          | exact hd.deriv.trans (hmin.hasDerivAt_eq_zero hd)
          | exact hd.deriv.trans (hmin.isLocalExtr.hasDerivAt_eq_zero hd)
        rw [hd.deriv] at hd0
        linear_combination hd0
      have hsum := diag (v+w) (by simp [Matrix.mulVec_add, hv, hw])
      rw [polar A hA, polar H hH, polar Z hZ] at hsum
      linear_combination (hsum - diag v hv - diag w hw) / 2
    · have hf : (s-t) * (a * B A v w + b * B H v w - d * B Z v w +
            b * (s+t) * B A v w) = 0 := by
        linear_combination es - et
      exact (mul_eq_zero.mp hf).resolve_left (sub_ne_zero.mpr hst)
  have constant : a * B H v w - c * B Z v w - b*s*t * B A v w = 0 := by
    linear_combination es - s * slope
  constructor
  · simp only [dotB]
    linear_combination a * slope - b * constant
  · intro r
    simp only [dotB, expand]
    linear_combination constant + r * slope
```
