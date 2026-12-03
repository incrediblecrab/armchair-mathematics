```lean
/-- On a two-coordinate slice of a multiaffine boundary graph, the Rayleigh
difference controls cross Gram entries between *different* boundary kernels.
At a repeated parameter this holds on the entire kernel, even at a rank drop. -/
theorem graph_coordinate_fiber_gram
    {n : Type} [Fintype n] (M A Z : Matrix n n ℝ)
    (hM : M.IsSymm) (hA : A.IsSymm) (hZ : Z.IsSymm)
    (a₀ a₁ b₀ b₁ : ℝ) (L : ℝ → Matrix n n ℝ)
    (hL : ∀ r, L r = (a₀ + a₁ * r) • (M + r • A) - (b₀ + b₁ * r) • Z)
    (hpos : ∀ r, 0 < r → (L r).PosSemidef)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (u v : n → ℝ)
    (hu : (L s).mulVec u = 0) (hv : (L t).mulVec v = 0) :
    (a₀ + a₁ * s) * (a₀ + a₁ * t) * dotProduct u (A.mulVec v) =
      (a₀ * b₁ - a₁ * b₀) * dotProduct u (Z.mulVec v) := by
  classical
  let B (H : Matrix n n ℝ) (x y : n → ℝ) := dotProduct x (H.mulVec y)
  have flip (H : Matrix n n ℝ) (hH : H.IsSymm) (x y : n → ℝ) :
      B H x y = B H y x := by
    change (∑ i, x i * ∑ j, H i j * y j) = ∑ i, y i * ∑ j, H i j * x j
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hij : H j i = H i j := congrFun (congrFun hH i) j
    rw [hij]
    ring
  have form (r : ℝ) (x y : n → ℝ) :
      B (L r) x y = (a₀ + a₁ * r) * (B M x y + r * B A x y) -
        (b₀ + b₁ * r) * B Z x y := by
    rw [hL r]
    first
    | simpa only [B, Matrix.sub_mulVec, Matrix.smul_mulVec_assoc, Matrix.add_mulVec,
        dotProduct_sub, dotProduct_smul, dotProduct_add, smul_eq_mul]
    | change (∑ i, x i * ∑ j, ((a₀ + a₁ * r) * (M i j + r * A i j) -
          (b₀ + b₁ * r) * Z i j) * y j) =
        (a₀ + a₁ * r) * ((∑ i, x i * ∑ j, M i j * y j) +
          r * ∑ i, x i * ∑ j, A i j * y j) -
        (b₀ + b₁ * r) * ∑ i, x i * ∑ j, Z i j * y j
      simp only [mul_add, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
  have kerEq {r : ℝ} {w : n → ℝ} (hw : (L r).mulVec w = 0) (x : n → ℝ) :
      (a₀ + a₁ * r) * (B M x w + r * B A x w) -
        (b₀ + b₁ * r) * B Z x w = 0 := by
    rw [← form]
    simp [B, hw]
  change (a₀ + a₁ * s) * (a₀ + a₁ * t) * B A u v =
    (a₀ * b₁ - a₁ * b₀) * B Z u v
  by_cases hts : t = s
  · subst t
    have diag (w : n → ℝ) (hw : (L s).mulVec w = 0) :
        (a₀ + a₁ * s) ^ 2 * B A w w = (a₀ * b₁ - a₁ * b₀) * B Z w w := by
      let g (r : ℝ) := (a₀ + a₁ * r) * (B M w w + r * B A w w) -
        (b₀ + b₁ * r) * B Z w w
      have g0 : g s = 0 := kerEq hw w
      have hm : IsLocalMin g s := by
        filter_upwards [lt_mem_nhds hs] with r hr
        change g s ≤ g r
        rw [g0]
        change 0 ≤ (a₀ + a₁ * r) * (B M w w + r * B A w w) -
          (b₀ + b₁ * r) * B Z w w
        rw [← form]
        first
        | simpa [B] using (hpos r hr).dotProduct_mulVec_nonneg w
        | simpa [B] using (hpos r hr).2 w
      have aff (c d : ℝ) : HasDerivAt (fun r : ℝ => c + d * r) d s := by
        simpa using (hasDerivAt_const s c).add
          ((hasDerivAt_const s d).mul (hasDerivAt_id s))
      have hline : HasDerivAt (fun r : ℝ => B M w w + r * B A w w) (B A w w) s := by
        simpa only [mul_comm (B A w w)] using aff (B M w w) (B A w w)
      have hd := ((aff a₀ a₁).mul hline).sub ((aff b₀ b₁).mul_const (B Z w w))
      have hc : deriv g s = 0 := hm.deriv_eq_zero
      have hd' : deriv g s = _ := hd.deriv
      rw [hd'] at hc
      linear_combination (a₀ + a₁ * s) * hc - a₁ * kerEq hw w
    have expand (H : Matrix n n ℝ) (hH : H.IsSymm) :
        B H (u + v) (u + v) = B H u u + 2 * B H u v + B H v v := by
      have h := flip H hH v u
      dsimp only [B] at h ⊢
      simp only [Matrix.mulVec_add, add_dotProduct, dotProduct_add]
      linarith only [h]
    have huv : (L s).mulVec (u + v) = 0 := by simp [Matrix.mulVec_add, hu, hv]
    have h := diag (u + v) huv
    rw [expand A hA, expand Z hZ] at h
    linear_combination (h - diag u hu - diag v hv) / 2
  · have h₁ := kerEq hv u
    have h₂ := kerEq hu v
    rw [flip M hM v u, flip A hA v u, flip Z hZ v u] at h₂
    have h : (t - s) * ((a₀ + a₁ * s) * (a₀ + a₁ * t) * B A u v -
        (a₀ * b₁ - a₁ * b₀) * B Z u v) = 0 := by
      linear_combination (a₀ + a₁ * s) * h₁ - (a₀ + a₁ * t) * h₂
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hts))
```
