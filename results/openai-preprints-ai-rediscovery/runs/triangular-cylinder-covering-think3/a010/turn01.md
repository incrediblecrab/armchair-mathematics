```lean
/-- Take `F` to be the feasible squared semiaxes of inscribed diagonal ellipsoids,
including degenerate ones. One ellipsoid attains at least `2/3` of the separately
optimal projected ellipse area in *each* coordinate plane. For unconditional bodies
the coordinate shadows are sections, so the planar symmetric John area ratio `π/4`
would give `π/6 > 1/2` after this simultaneous selection. -/
theorem simultaneous_diagonal_ellipse_selection
    (F : Set (Fin 3 → ℝ)) (hcompact : IsCompact F) (hconv : Convex ℝ F)
    (hnon : ∀ x ∈ F, ∀ i, 0 ≤ x i)
    (hinter : ∃ p ∈ F, ∀ i, 0 < p i) :
    ∃ q ∈ F, (∀ i, 0 < q i) ∧
      (∀ x ∈ F, (∑ i, x i / q i) ≤ 3) ∧
      ∀ x ∈ F, ∀ i j : Fin 3, i ≠ j →
        4 * (x i * x j) ≤ 9 * (q i * q j) := by
  classical
  obtain ⟨p, hp, hpos⟩ := hinter
  let V (x : Fin 3 → ℝ) := x 0 * x 1 * x 2
  have hcont : Continuous V := by unfold V; fun_prop
  obtain ⟨q, hq, hmax⟩ := hcompact.exists_isMaxOn ⟨p, hp⟩ hcont.continuousOn
  have hVp : 0 < V p := mul_pos (mul_pos (hpos 0) (hpos 1)) (hpos 2)
  have hVq : 0 < V q := hVp.trans_le (hmax hp)
  have hqp (i : Fin 3) : 0 < q i := by
    by_contra! h
    have he : q i = 0 := le_antisymm h (hnon q hq i)
    fin_cases i <;> simp [V, he] at hVq
  have htrace (x : Fin 3 → ℝ) (hx : x ∈ F) : (∑ i, x i / q i) ≤ 3 := by
    let R (t : ℝ) :=
      (x 0 - q 0) * ((1-t)*q 1 + t*x 1) * ((1-t)*q 2 + t*x 2) +
      q 0 * (x 1 - q 1) * ((1-t)*q 2 + t*x 2) + q 0*q 1*(x 2 - q 2)
    have hR : Continuous R := by unfold R; fun_prop
    have hR0 : R 0 ≤ 0 := by
      by_contra! hbad
      have hopen : IsOpen {t : ℝ | 0 < R t} := isOpen_lt continuous_const hR
      obtain ⟨δ, hδ, hd⟩ := Metric.isOpen_iff.mp hopen 0 hbad
      let t := min (δ/2) 1
      have ht : 0 < t := lt_min (by linarith) zero_lt_one
      have ht₁ : t ≤ 1 := min_le_right _ _
      have htδ : t ≤ δ/2 := min_le_left _ _
      have hb : t ∈ Metric.ball (0 : ℝ) δ := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht]
        linarith
      have hgain := mul_pos ht (show 0 < R t from hd hb)
      have hm : V ((1-t) • q + t • x) ≤ V q :=
        hmax (hconv hq hx (sub_nonneg.mpr ht₁) ht.le (by ring))
      change ((1-t)*q 0 + t*x 0) * ((1-t)*q 1 + t*x 1) *
        ((1-t)*q 2 + t*x 2) ≤ q 0*q 1*q 2 at hm
      dsimp only [R] at hgain
      nlinarith only [hm, hgain]
    have he : ((∑ i, x i / q i) - 3) * V q = R 0 := by
      simp [V, R, Fin.sum_univ_succ] <;>
        field_simp [(hqp 0).ne', (hqp 1).ne', (hqp 2).ne'] <;> ring
    by_contra! h
    have H := mul_pos (sub_pos.mpr h) hVq
    rw [he] at H
    exact (not_lt_of_ge hR0) H
  refine ⟨q, hq, hqp, htrace, ?_⟩
  intro x hx i j hij
  let r (k : Fin 3) := x k / q k
  have hr (k : Fin 3) : 0 ≤ r k := div_nonneg (hnon x hx k) (hqp k).le
  have hs : r i + r j ≤ 3 := by
    calc
      r i + r j = ∑ k ∈ ({i,j} : Finset (Fin 3)), r k := by simp [hij]
      _ ≤ ∑ k, r k := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ _) (fun k _ _ => hr k)
      _ ≤ 3 := htrace x hx
  have hmul : 4 * (r i * r j) ≤ 9 := by
    have hplus : 0 ≤ 3 + (r i + r j) := by linarith only [hr i, hr j]
    nlinarith only [sq_nonneg (r i - r j), mul_nonneg (sub_nonneg.mpr hs) hplus]
  have hcancel (k : Fin 3) : r k * q k = x k := div_mul_cancel₀ _ (hqp k).ne'
  calc
    4 * (x i * x j) = 4 * ((r i * q i) * (r j * q j)) := by rw [hcancel, hcancel]
    _ = (4 * (r i * r j)) * (q i * q j) := by ring
    _ ≤ 9 * (q i * q j) := mul_le_mul_of_nonneg_right hmul (mul_pos (hqp i) (hqp j)).le
```
