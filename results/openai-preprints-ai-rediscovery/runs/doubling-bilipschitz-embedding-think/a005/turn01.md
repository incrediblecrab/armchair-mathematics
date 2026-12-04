```lean
theorem anchored_partition_menu
    {X Y I : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (A : Finset X) (hA : A.Nonempty)
    (piece : I → Finset X) (hne : ∀ i, (piece i).Nonempty)
    (tag : X → I) (hmem : ∀ x, x ∈ piece (tag x))
    (f : X → Y) (m : ℕ) (g : I → Fin m → X → ℝ)
    (K M D : ℝ) (hK : 1 ≤ K) (hM : 1 ≤ M) (hD : 1 ≤ D)
    (hf : ∀ x y, dist (f x) (f y) ≤ dist x y)
    (hbase : ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ K * dist (f x) (f y))
    (hboundary : ∀ x y, tag x ≠ tag y → ∃ z ∈ A, dist x z ≤ M * dist x y)
    (hlip : ∀ i j, ∀ x ∈ piece i, ∀ y ∈ piece i,
      |g i j x - g i j y| ≤ dist x y)
    (hdetect : ∀ i, ∀ x ∈ piece i, ∀ y ∈ piece i,
      ∃ j, dist x y ≤ D * |g i j x - g i j y|) :
    ∃ u : Option (Option (Fin m)) → X → ℝ,
      (∀ j x y, |u j x - u j y| ≤ dist x y) ∧
      ∀ x y, ∃ i j, |u i x - u j y| ≤ dist x y ∧
        dist x y ≤ D * (K * dist (f x) (f y) +
          (2 * (1 + K) * M) * |u i x - u j y|) := by
  classical
  have k0 : 0 ≤ K := zero_le_one.trans hK
  have d0 : 0 ≤ D := zero_le_one.trans hD
  have mp : 0 < M := zero_lt_one.trans_le hM
  have ep : 0 < 1 + K := by linarith
  let L : ℝ := 2 * (1 + K) * M
  have lp : 0 < L := by dsimp [L]; positivity
  have eL : 1 + K ≤ L := by
    dsimp [L]
    nlinarith only [mul_le_mul_of_nonneg_left hM ep.le, ep.le]

  have twoSided (v : X → ℝ) (δ : X → X → ℝ)
      (sym : ∀ x y, δ x y = δ y x) (step : ∀ x y, v x - v y ≤ δ x y) :
      ∀ x y, |v x - v y| ≤ δ x y := by
    intro x y
    have h := step y x
    rw [sym y x] at h
    exact abs_le.mpr ⟨by linarith, step x y⟩
  have envelope (s : Finset X) (hs : s.Nonempty) (v : X → ℝ)
      (δ : X → X → ℝ) (diag : ∀ x, δ x x = 0)
      (sym : ∀ x y, δ x y = δ y x)
      (tri : ∀ x y z, δ x z ≤ δ x y + δ y z)
      (good : ∀ x ∈ s, ∀ y ∈ s, v x - v y ≤ δ x y) :
      ∃ V : X → ℝ, (∀ x ∈ s, V x = v x) ∧
        ∀ x y, |V x - V y| ≤ δ x y := by
    have mins (x : X) := Finset.exists_min_image s (fun z => v z + δ x z) hs
    choose t ht hmin using mins
    let V (x : X) := v (t x) + δ x (t x)
    have ub (x z : X) (hz : z ∈ s) : V x ≤ v z + δ x z := hmin x z hz
    refine ⟨V, ?_, twoSided V δ sym ?_⟩
    · intro x hx
      apply le_antisymm
      · simpa only [diag, add_zero] using ub x x hx
      · change v x ≤ v (t x) + δ x (t x)
        linarith only [good x hx (t x) (ht x)]
    · intro x y
      have h := ub x (t y) (ht y)
      change V x - (v (t y) + δ y (t y)) ≤ δ x y
      linarith only [h, tri x y (t y)]

  have localExt (i : I) (j : Fin m) :
      ∃ G : X → ℝ, (∀ x ∈ piece i, G x = g i j x) ∧
        ∀ x y, |G x - G y| ≤ dist x y := by
    apply envelope (piece i) (hne i) (g i j) dist dist_self dist_comm dist_triangle
    intro x hx y hy
    exact (le_abs_self _).trans (hlip i j x hx y hy)
  choose G agree gLip using localExt
  -- Subtract an extension of the anchor values that varies only through f.
  have baseExt (i : I) (j : Fin m) :
      ∃ B : X → ℝ, (∀ x ∈ A, B x = G i j x) ∧
        ∀ x y, |B x - B y| ≤ K * dist (f x) (f y) := by
    apply envelope A hA (G i j) (fun x y => K * dist (f x) (f y))
    · intro x; simp
    · intro x y; rw [dist_comm (f x) (f y)]
    · intro x y z
      simpa only [mul_add] using
        mul_le_mul_of_nonneg_left (dist_triangle (f x) (f y) (f z)) k0
    · intro x hx y hy
      exact (le_abs_self _).trans ((gLip i j x y).trans (hbase x hx y hy))
  choose B onBase bLip using baseExt
  let R (i : I) (j : Fin m) (x : X) := G i j x - B i j x
  have rLip (i : I) (j : Fin m) (x y : X) :
      |R i j x - R i j y| ≤ (1 + K) * dist x y := by
    have he : R i j x - R i j y =
        (G i j x - G i j y) + -(B i j x - B i j y) := by dsimp [R]; ring
    rw [he]
    calc
      _ ≤ |G i j x - G i j y| + |-(B i j x - B i j y)| := abs_add_le _ _
      _ ≤ dist x y + K * dist x y := by
        rw [abs_neg]
        exact add_le_add (gLip i j x y)
          ((bLip i j x y).trans (mul_le_mul_of_nonneg_left (hf x y) k0))
      _ = _ := by ring

  have nearest (x : X) := Finset.exists_min_image A (dist x) hA
  choose a ha amin using nearest
  let r (x : X) := dist x (a x)
  have r0 (x : X) : 0 ≤ r x := dist_nonneg
  have radiusLip : ∀ x y, |r x - r y| ≤ dist x y := by
    apply twoSided r dist dist_comm
    intro x y
    change dist x (a x) - dist y (a y) ≤ dist x y
    linarith only [amin x (a y) (ha y), dist_triangle x y (a y)]
  have small (x y : X) (ht : tag x ≠ tag y) : r x ≤ M * dist x y := by
    obtain ⟨z, hz, h⟩ := hboundary x y ht
    exact (amin x z hz).trans h
  have size (i : I) (j : Fin m) (x : X) : |R i j x| ≤ (1 + K) * r x := by
    have hz : R i j (a x) = 0 := sub_eq_zero.mpr (onBase i j (a x) (ha x)).symm
    simpa only [hz, sub_zero, r] using rLip i j x (a x)

  let w (j : Fin m) (x : X) := R (tag x) j x
  have wLip (j : Fin m) (x y : X) : |w j x - w j y| ≤ L * dist x y := by
    by_cases ht : tag x = tag y
    · change |R (tag x) j x - R (tag y) j y| ≤ _
      rw [ht]
      exact (rLip _ j x y).trans (mul_le_mul_of_nonneg_right eL dist_nonneg)
    · have sy : r y ≤ M * dist x y := by
        simpa only [dist_comm y x] using small y x (Ne.symm ht)
      calc
        |w j x - w j y| ≤ |w j x| + |w j y| := by
          simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (w j x) (-(w j y))
        _ ≤ (1 + K) * (M * dist x y) + (1 + K) * (M * dist x y) :=
          add_le_add
            ((size (tag x) j x).trans (mul_le_mul_of_nonneg_left (small x y ht) ep.le))
            ((size (tag y) j y).trans (mul_le_mul_of_nonneg_left sy ep.le))
        _ = _ := by dsimp [L]; ring

  let u : Option (Option (Fin m)) → X → ℝ
    | none => fun _ => 0
    | some none => fun x => r x / M
    | some (some j) => fun x => w j x / L
  have scaled (s t c : ℝ) (hc : 0 < c) : |s/c - t/c| = |s-t|/c := by
    rw [← sub_div, abs_div, abs_of_pos hc]
  have uLip (j : Option (Option (Fin m))) (x y : X) :
      |u j x - u j y| ≤ dist x y := by
    cases j with
    | none => simpa only [u, sub_self, abs_zero] using (dist_nonneg : 0 ≤ dist x y)
    | some j =>
      cases j with
      | none =>
        change |r x / M - r y / M| ≤ _
        rw [scaled _ _ _ mp]
        apply (div_le_iff₀ mp).mpr
        exact (radiusLip x y).trans (by
          simpa only [mul_one] using mul_le_mul_of_nonneg_left hM
            (dist_nonneg : 0 ≤ dist x y))
      | some j =>
        change |w j x / L - w j y / L| ≤ _
        rw [scaled _ _ _ lp]
        exact (div_le_iff₀ lp).mpr (by
          simpa only [mul_comm L (dist x y)] using wLip j x y)

  refine ⟨u, uLip, ?_⟩
  intro x y
  by_cases ht : tag x = tag y
  · have hy : y ∈ piece (tag x) := ht.symm ▸ hmem y
    obtain ⟨j, hj⟩ := hdetect (tag x) x (hmem x) y hy
    have hG : dist x y ≤ D * |G (tag x) j x - G (tag x) j y| := by
      rwa [agree _ _ x (hmem x), agree _ _ y hy]
    have he : G (tag x) j x - G (tag x) j y =
        (w j x - w j y) + (B (tag x) j x - B (tag x) j y) := by
      dsimp only [w, R]
      rw [← ht] <;> ring
    refine ⟨some (some j), some (some j), uLip _ x y, ?_⟩
    change dist x y ≤ D * (K * dist (f x) (f y) + L * |w j x / L - w j y / L|)
    rw [scaled _ _ _ lp]
    have cancel : L * (|w j x - w j y| / L) = |w j x - w j y| := by
      field_simp [lp.ne']
    rw [cancel]
    apply hG.trans (mul_le_mul_of_nonneg_left ?_ d0)
    rw [he]
    linarith only [abs_add_le (w j x - w j y) (B (tag x) j x - B (tag x) j y),
      bLip (tag x) j x y]
  · let s := max (r x) (r y)
    have sy : r y ≤ M * dist x y := by
      simpa only [dist_comm y x] using small y x (Ne.symm ht)
    have hs : s ≤ M * dist x y := max_le (small x y ht) sy
    obtain ⟨i, j, gap⟩ :
        ∃ i j : Option (Option (Fin m)), |u i x - u j y| = s / M := by
      rcases le_total (r x) (r y) with h | h
      · refine ⟨none, some none, ?_⟩
        change |0 - r y / M| = max (r x) (r y) / M
        rw [zero_sub, abs_neg, abs_of_nonneg (div_nonneg (r0 y) mp.le), max_eq_right h]
      · refine ⟨some none, none, ?_⟩
        change |r x / M - 0| = max (r x) (r y) / M
        rw [sub_zero, abs_of_nonneg (div_nonneg (r0 x) mp.le), max_eq_left h]
    refine ⟨i, j, ?_, ?_⟩
    · rw [gap]
      exact (div_le_iff₀ mp).mpr (by simpa only [mul_comm M (dist x y)] using hs)
    · have hax : dist (f (a x)) (f x) ≤ r x := by
        rw [dist_comm (f (a x)) (f x)]
        exact hf x (a x)
      have hay : dist (f y) (f (a y)) ≤ r y := hf y (a y)
      have hab : dist (f (a x)) (f (a y)) ≤ r x + dist (f x) (f y) + r y := by
        linarith only [hax, hay, dist_triangle (f (a x)) (f x) (f (a y)),
          dist_triangle (f x) (f y) (f (a y))]
      have hab' := (hbase (a x) (ha x) (a y) (ha y)).trans
        (mul_le_mul_of_nonneg_left hab k0)
      have tx : dist x y ≤ r x + dist (a x) y := dist_triangle x (a x) y
      have ty : dist (a x) y ≤ dist (a x) (a y) + r y := by
        simpa only [r, dist_comm (a y) y] using dist_triangle (a x) (a y) y
      have hsum : (1 + K) * (r x + r y) ≤ (1 + K) * (s + s) :=
        mul_le_mul_of_nonneg_left
          (add_le_add (le_max_left _ _) (le_max_right _ _)) ep.le
      have cancel : L * (s / M) = 2 * (1 + K) * s := by
        dsimp only [L]
        field_simp [mp.ne'] <;> ring
      change dist x y ≤ D * (K * dist (f x) (f y) + L * |u i x - u j y|)
      apply le_trans _ (show K * dist (f x) (f y) + L * |u i x - u j y| ≤
          D * (K * dist (f x) (f y) + L * |u i x - u j y|) by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hD
          (show 0 ≤ K * dist (f x) (f y) + L * |u i x - u j y| by positivity))
      rw [gap, cancel]
      linarith only [tx, ty, hab', hsum]
```
