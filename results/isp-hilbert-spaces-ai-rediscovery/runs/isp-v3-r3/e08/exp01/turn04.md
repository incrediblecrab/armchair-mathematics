```lean
section RiccatiCorrections

variable {M N : Type} [NormedAddCommGroup M] [NormedSpace ℂ M]
  [NormedAddCommGroup N] [NormedSpace ℂ N] [CompleteSpace N]

set_option maxHeartbeats 1500000 in
theorem riccati_solution_of_summable_corrections
    (A : M →L[ℂ] M) (E : N →L[ℂ] M) (C : M →L[ℂ] N) (D : N →L[ℂ] N)
    (X : ℕ → M →L[ℂ] N) (habs : Summable fun n => ‖X n‖)
    (h0 : (X 0).comp A - D.comp (X 0) = C)
    (hstep : ∀ n : ℕ, (X (n+1)).comp A - D.comp (X (n+1)) =
      -(∑ p ∈ Finset.antidiagonal n, (X p.1).comp (E.comp (X p.2)))) :
    let S := ∑' n, X n
    S.comp A - D.comp S = C - S.comp (E.comp S) := by
  classical
  let S := ∑' n, X n
  let L : (M →L[ℂ] N) →L[ℂ] (M →L[ℂ] N) :=
    (ContinuousLinearMap.compL ℂ M M N).flip A - ContinuousLinearMap.compL ℂ M N N D
  let b (p : ℕ × ℕ) := (X p.1).comp (E.comp (X p.2))
  let d (n : ℕ) := ∑ p ∈ Finset.antidiagonal n, b p
  let leftQ (U : M →L[ℂ] N) :=
    ((ContinuousLinearMap.compL ℂ M M N) U).comp ((ContinuousLinearMap.compL ℂ M N M) E)
  let rightQ (V : M →L[ℂ] N) := (ContinuousLinearMap.compL ℂ M M N).flip (E.comp V)
  have hs : Summable X := habs.of_norm
  have hm : Summable fun p : ℕ × ℕ => ‖X p.1‖ * ‖X p.2‖ :=
    summable_mul_of_summable_norm (by simpa using habs) (by simpa using habs)
  have hb : Summable b := by
    apply Summable.of_norm_bounded (hm.mul_right ‖E‖)
    intro p
    calc
      ‖b p‖ ≤ ‖X p.1‖ * ‖E.comp (X p.2)‖ := (X p.1).opNorm_comp_le _
      _ ≤ ‖X p.1‖ * (‖E‖ * ‖X p.2‖) :=
        mul_le_mul_of_nonneg_left (E.opNorm_comp_le _) (norm_nonneg _)
      _ = _ := by ring
  have hprod : (∑' p, b p) = S.comp (E.comp S) := by
    calc
      _ = ∑' i, ∑' j, b (i,j) := hb.tsum_prod
      _ = ∑' i, rightQ S (X i) := by
        apply tsum_congr
        intro i
        exact ((leftQ (X i)).map_tsum hs).symm
      _ = _ := ((rightQ S).map_tsum hs).symm
  let e : (Σ n : ℕ, ↥(Finset.antidiagonal n)) ≃ ℕ × ℕ :=
    { toFun := fun w => w.2.val
      invFun := fun p => ⟨p.1 + p.2, ⟨p, Finset.mem_antidiagonal.mpr rfl⟩⟩
      left_inv := by
        rintro ⟨n, ⟨p, hp⟩⟩
        obtain rfl : p.1 + p.2 = n := Finset.mem_antidiagonal.mp hp
        rfl
      right_inv := fun _ => rfl }
  have hd : (∑' n, d n) = ∑' p, b p := by
    have hbe : Summable (b ∘ e) := e.summable_iff.mpr hb
    calc
      _ = ∑' n : ℕ, ∑' k : ↥(Finset.antidiagonal n), b k.val := by
        apply tsum_congr
        intro n
        exact (Finset.tsum_subtype _ b).symm
      _ = ∑' w, b (e w) := hbe.tsum_sigma.symm
      _ = _ := e.tsum_eq b
  have hL0 : L (X 0) = C := h0
  have hLstep : ∀ n : ℕ, L (X (n+1)) = -d n := hstep
  change L S = C - S.comp (E.comp S)
  calc
    L S = ∑' n, L (X n) := L.map_tsum hs
    _ = L (X 0) + ∑' n, L (X (n+1)) := (L.summable hs).tsum_eq_zero_add
    _ = C - S.comp (E.comp S) := by
      simp only [hL0, hLstep, tsum_neg, hd, hprod, sub_eq_add_neg]

set_option maxHeartbeats 1500000 in
theorem riccati_small_solution
    (A : M →L[ℂ] M) (E : N →L[ℂ] M) (C : M →L[ℂ] N) (D : N →L[ℂ] N)
    (R : (M →L[ℂ] N) →L[ℂ] (M →L[ℂ] N))
    (hR : ∀ Z, (R Z).comp A - D.comp (R Z) = Z)
    (hsmall : 4 * ‖R‖ ^ 2 * ‖E‖ * ‖C‖ < 1) :
    ∃ X : M →L[ℂ] N, ‖X‖ ≤ 2 * ‖R‖ * ‖C‖ ∧
      X.comp A - D.comp X = C - X.comp (E.comp X) := by
  let ρ := 2 * ‖R‖ * ‖C‖
  let K : NNReal := ⟨4 * ‖R‖ ^ 2 * ‖E‖ * ‖C‖, by positivity⟩
  let Q (X Y : M →L[ℂ] N) := X.comp (E.comp Y)
  let F (X : M →L[ℂ] N) := R (C - Q X X)
  let s := Metric.closedBall (0 : M →L[ℂ] N) ρ
  have hρ : 0 ≤ ρ := mul_nonneg (mul_nonneg (by norm_num) (norm_nonneg R)) (norm_nonneg C)
  have mem (X : M →L[ℂ] N) : X ∈ s ↔ ‖X‖ ≤ ρ := by
    change dist X 0 ≤ ρ ↔ _
    rw [dist_zero_right]
  have hQ (X Y : M →L[ℂ] N) : ‖Q X Y‖ ≤ ‖X‖ * (‖E‖ * ‖Y‖) :=
    (X.opNorm_comp_le _).trans
      (mul_le_mul_of_nonneg_left (E.opNorm_comp_le Y) (norm_nonneg X))
  have hd (X Y : M →L[ℂ] N) :
      Q X X - Q Y Y = Q (X - Y) X + Q Y (X - Y) := by
    ext m
    change X (E (X m)) - Y (E (Y m)) =
      (X (E (X m)) - Y (E (X m))) + Y (E (X m - Y m))
    simp only [map_sub]
    abel
  have hball : Set.MapsTo F s s := by
    intro X hX
    apply (mem _).mpr
    have hx := (mem X).mp hX
    calc
      ‖F X‖ ≤ ‖R‖ * ‖C - Q X X‖ := R.le_opNorm _
      _ ≤ ‖R‖ * (‖C‖ + ‖X‖ * (‖E‖ * ‖X‖)) :=
        mul_le_mul_of_nonneg_left
          ((norm_sub_le _ _).trans (add_le_add_left (hQ X X) _)) (norm_nonneg R)
      _ ≤ ‖R‖ * (‖C‖ + ρ * (‖E‖ * ρ)) := by gcongr
      _ = ‖R‖ * ‖C‖ + (4 * ‖R‖ ^ 2 * ‖E‖ * ‖C‖) * (‖R‖ * ‖C‖) := by
        dsimp [ρ]; ring
      _ ≤ ‖R‖ * ‖C‖ + 1 * (‖R‖ * ‖C‖) :=
        add_le_add_left (mul_le_mul_of_nonneg_right hsmall.le
          (mul_nonneg (norm_nonneg R) (norm_nonneg C))) _
      _ = ρ := by dsimp [ρ]; ring
  have hcon : ContractingWith K (Set.MapsTo.restrict F s s hball) := by
    refine ⟨hsmall, LipschitzWith.of_dist_le_mul ?_⟩
    intro x y
    change dist (F x.val) (F y.val) ≤ (K : ℝ) * dist x.val y.val
    simp only [dist_eq_norm]
    have hx := (mem x.val).mp x.property
    have hy := (mem y.val).mp y.property
    have heq : F x.val - F y.val = -R (Q x.val x.val - Q y.val y.val) := by
      dsimp only [F]
      rw [← map_sub, ← map_neg]
      congr 1
      abel
    calc
      ‖F x.val - F y.val‖ = ‖R (Q x.val x.val - Q y.val y.val)‖ := by
        rw [heq, norm_neg]
      _ ≤ ‖R‖ * ‖Q x.val x.val - Q y.val y.val‖ := R.le_opNorm _
      _ ≤ ‖R‖ * (‖Q (x.val - y.val) x.val‖ + ‖Q y.val (x.val - y.val)‖) := by
        rw [hd]
        exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg R)
      _ ≤ ‖R‖ * (‖x.val - y.val‖ * (‖E‖ * ‖x.val‖) +
          ‖y.val‖ * (‖E‖ * ‖x.val - y.val‖)) :=
        mul_le_mul_of_nonneg_left (add_le_add (hQ _ _) (hQ _ _)) (norm_nonneg R)
      _ ≤ ‖R‖ * (‖x.val - y.val‖ * (‖E‖ * ρ) +
          ρ * (‖E‖ * ‖x.val - y.val‖)) := by gcongr
      _ = (K : ℝ) * ‖x.val - y.val‖ := by dsimp [K, ρ]; ring
  have h0 : (0 : M →L[ℂ] N) ∈ s := (mem _).mpr (by simpa only [norm_zero] using hρ)
  have hc : IsComplete s := Metric.isClosed_closedBall.isComplete
  obtain ⟨X, hXs, hfix, _⟩ :=
    ContractingWith.exists_fixedPoint' hc hball hcon h0 (edist_ne_top _ _)
  have h := hR (C - Q X X)
  change (F X).comp A - D.comp (F X) = C - Q X X at h
  change F X = X at hfix
  rw [hfix] at h
  exact ⟨X, (mem X).mp hXs, h⟩

end RiccatiCorrections
```
