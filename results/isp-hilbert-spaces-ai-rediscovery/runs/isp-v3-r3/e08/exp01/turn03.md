```lean
section RiccatiSmall

variable {M N : Type} [NormedAddCommGroup M] [NormedSpace ℂ M]
  [NormedAddCommGroup N] [NormedSpace ℂ N] [CompleteSpace N]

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
        add_le_add_left (mul_le_mul_of_nonneg_right hsmall.le (by positivity)) _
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
  have h0 : (0 : M →L[ℂ] N) ∈ s := (mem _).mpr (by simp only [norm_zero]; dsimp [ρ]; positivity)
  have hc : IsComplete s := Metric.isClosed_closedBall.isComplete
  obtain ⟨X, hXs, hfix, _⟩ :=
    ContractingWith.exists_fixedPoint' hc hball hcon h0 (edist_ne_top _ _)
  have h := hR (C - Q X X)
  change (F X).comp A - D.comp (F X) = C - Q X X at h
  change F X = X at hfix
  rw [hfix] at h
  exact ⟨X, (mem X).mp hXs, h⟩

end RiccatiSmall

#check (by first | exact @Equiv.sigmaFiberEquiv | exact () : _)
#check (by first | exact @Equiv.summable_iff | exact () : _)
#check (by first | exact @Equiv.tsum_eq | exact () : _)
#check (by first | exact @Summable.tsum_sigma | exact () : _)
#check (by first | exact @HasSum.sigma | exact () : _)
#check (by first | exact @tsum_fiberwise | exact () : _)
#check (by first | exact @Finset.Nat.sigmaAntidiagonalEquivProd | exact @Nat.sigmaAntidiagonalEquivProd | exact () : _)
#check (by first | exact @Finset.Nat.mem_antidiagonal | exact () : _)
#check (by first | exact @Finset.tsum_subtype | exact @Finset.sum_attach | exact () : _)
#check (by first | exact @Summable.of_norm | exact () : _)
#check (by first | exact @ContinuousLinearMap.summable | exact () : _)
#check (by first | exact @Summable.mapL | exact () : _)
#check (by first | exact @Summable.tsum_eq_zero_add | exact () : _)
```
