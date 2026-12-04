```lean
open Set MeasureTheory
open scoped InnerProductSpace

local notation "V₃" => EuclideanSpace ℝ (Fin 3)

private theorem sparse_work_witness {I : Type*} (k : ℕ) :
    ∀ (A : Fin k → I → ℝ) (X : I → ℝ),
    (¬ ∃ b : Fin k → ℝ, ∀ z, X z = ∑ j, b j * A j z) →
    ∃ m : ℕ, m ≤ k + 1 ∧ ∃ z : Fin m → I, ∃ w : Fin m → ℝ,
      (∀ j, ∑ i, w i * A j (z i) = 0) ∧ ∑ i, w i * X (z i) = 1 := by
  classical
  induction k with
  | zero =>
    intro A X hn
    have hex : ∃ z, X z ≠ 0 := by
      by_contra! h
      exact hn ⟨0, fun z => by simp [h z]⟩
    obtain ⟨q, hq⟩ := hex
    refine ⟨1, by omega, fun _ => q, fun _ => (X q)⁻¹, fun j => Fin.elim0 j, ?_⟩
    simp [hq]
  | succ k ih =>
    intro A X hn
    by_cases hz : ∀ z, A 0 z = 0
    · have hno : ¬ ∃ b : Fin k → ℝ, ∀ z, X z = ∑ j, b j * A j.succ z := by
        rintro ⟨b, hb⟩
        apply hn
        refine ⟨Fin.cons 0 b, fun z => ?_⟩
        simpa [Fin.sum_univ_succ] using hb z
      obtain ⟨m, hm, z, w, hw, hx⟩ := ih (fun j => A j.succ) X hno
      refine ⟨m, by omega, z, w, ?_, hx⟩
      intro j
      refine Fin.cases ?_ (fun i => hw i) j
      simp [hz]
    · push_neg at hz
      obtain ⟨q, hq⟩ := hz
      let d (z : I) := A 0 z / A 0 q
      have hd (z : I) : d z * A 0 q = A 0 z := div_mul_cancel₀ _ hq
      let D (j : Fin k) (z : I) := A j.succ z - d z * A j.succ q
      let Y (z : I) := X z - d z * X q
      have hsum (b : Fin k → ℝ) (z : I) :
          ∑ j, b j * D j z =
            (∑ j, b j * A j.succ z) - d z * ∑ j, b j * A j.succ q := by
        simp only [D, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, mul_left_comm]
      have hno : ¬ ∃ b : Fin k → ℝ, ∀ z, Y z = ∑ j, b j * D j z := by
        rintro ⟨b, hb⟩
        let u := (X q - ∑ j, b j * A j.succ q) / A 0 q
        have hu : u * A 0 q = X q - ∑ j, b j * A j.succ q := div_mul_cancel₀ _ hq
        apply hn
        refine ⟨Fin.cons u b, fun z => ?_⟩
        rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        have h := hb z
        rw [hsum] at h
        change X z - d z * X q = _ at h
        calc
          X z = d z * (X q - ∑ j, b j * A j.succ q) + ∑ j, b j * A j.succ z := by
            linear_combination h
          _ = _ := by rw [← hu, ← hd z]; ring
      obtain ⟨m, hm, z, w, hw, hx⟩ := ih D Y hno
      let z' : Fin (m + 1) → I := Fin.cons q z
      let w' : Fin (m + 1) → ℝ := Fin.cons (-(∑ i, w i * d (z i))) w
      have hrow (g : I → ℝ) :
          ∑ i, w' i * g (z' i) = ∑ i, w i * (g (z i) - d (z i) * g q) := by
        rw [Fin.sum_univ_succ]
        simp only [z', w', Fin.cons_zero, Fin.cons_succ, neg_mul, Finset.sum_mul,
          mul_sub, Finset.sum_sub_distrib, mul_assoc]
        ring
      refine ⟨m + 1, by omega, z', w', ?_, ?_⟩
      · intro j
        rw [hrow (A j)]
        refine Fin.cases ?_ (fun i => hw i) j
        simp [hd]
      · rw [hrow X]
        exact hx

/-- If the profile work cannot be matched, at most `k + 1` fixed loops detect
a positive force oscillation, uniformly over all pressures and modulation rates.
For a rescaled force `H y = r^3 • f (a + r • y) t`, the constant `h` can in
particular be taken to be `r^3 • f a t`. -/
theorem finite_loop_force_oscillation_floor
    {I : Type*} {k : ℕ} (γ v : I → ℝ → V₃)
    (hv : ∀ z, Continuous (v z)) (hγ : ∀ z s, HasDerivAt (γ z) (v z s) s)
    (hend : ∀ z, γ z 0 = γ z 1)
    (X : V₃ → V₃) (B : Fin k → V₃ → V₃)
    (hX : Continuous X) (hB : ∀ j, Continuous (B j))
    (hbad : ¬ ∃ b : Fin k → ℝ, ∀ z,
      (∫ s in (0 : ℝ)..1, inner ℝ (X (γ z s)) (v z s)) =
        ∑ j, b j * ∫ s in (0 : ℝ)..1, inner ℝ (B j (γ z s)) (v z s)) :
    ∃ m : ℕ, m ≤ k + 1 ∧ ∃ z : Fin m → I, ∃ δ : ℝ, 0 < δ ∧
      ∀ (b : Fin k → ℝ) (p : V₃ → ℝ) (H : V₃ → V₃) (h : V₃),
        Differentiable ℝ p → Continuous H →
        (∀ y d, inner ℝ (X y) d = (∑ j, b j * inner ℝ (B j y) d) +
          fderiv ℝ p y d + inner ℝ (H y) d) →
        ∃ i : Fin m, ∃ s ∈ Icc (0 : ℝ) 1, δ ≤ ‖H (γ (z i) s) - h‖ := by
  classical
  let W (Y : V₃ → V₃) (l : I) := ∫ s in (0 : ℝ)..1, inner ℝ (Y (γ l s)) (v l s)
  obtain ⟨m, hm, z, w, hkill, hunit⟩ :=
    sparse_work_witness k (fun j => W (B j)) (W X) hbad
  choose M hM using fun i : Fin m =>
    (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn (hv (z i)).continuousOn
  let S := ∑ i, |w i| * max (M i) 0
  have hS : 0 ≤ S := Finset.sum_nonneg fun i _ =>
    mul_nonneg (abs_nonneg _) (le_max_right _ _)
  let δ := (S + 1)⁻¹
  have hpos : 0 < S + 1 := by linarith
  have hδ : 0 < δ := inv_pos.mpr hpos
  have hid : δ * (S + 1) = 1 := inv_mul_cancel₀ hpos.ne'
  refine ⟨m, hm, z, δ, hδ, ?_⟩
  intro b p H h hp hH hbal
  by_contra hnone
  let E (i : Fin m) (s : ℝ) := inner ℝ (H (γ (z i) s) - h) (v (z i) s)
  let e (i : Fin m) := ∫ s in (0 : ℝ)..1, E i s
  have hsmall (i : Fin m) : |e i| ≤ δ * max (M i) 0 := by
    have hb (s : ℝ) (hs : s ∈ uIoc (0 : ℝ) 1) : ‖E i s‖ ≤ δ * max (M i) 0 := by
      rw [uIoc_of_le zero_le_one] at hs
      have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2⟩
      have hlt : ‖H (γ (z i) s) - h‖ < δ := lt_of_not_ge fun Hle =>
        hnone ⟨i, s, hs', Hle⟩
      exact (norm_inner_le_norm _ _).trans (mul_le_mul hlt.le
        ((hM i s hs').trans (le_max_left _ _)) (norm_nonneg _) hδ.le)
    simpa [e, Real.norm_eq_abs] using intervalIntegral.norm_integral_le_of_norm_le_const hb
  have hread (i : Fin m) : W X (z i) = (∑ j, b j * W (B j) (z i)) + e i := by
    let l := z i
    have hcγ : Continuous (γ l) :=
      continuous_iff_continuousAt.mpr fun s => (hγ l s).continuousAt
    let U (s : ℝ) := inner ℝ (X (γ l s)) (v l s)
    let D (j : Fin k) (s : ℝ) := inner ℝ (B j (γ l s)) (v l s)
    let T (s : ℝ) := ∑ j, b j * D j s
    have hU : Continuous U := (hX.comp hcγ).inner (hv l)
    have hD (j : Fin k) : Continuous (D j) := ((hB j).comp hcγ).inner (hv l)
    have hT : Continuous T := by dsimp only [T]; fun_prop
    have hE : Continuous (E i) := ((hH.comp hcγ).sub continuous_const).inner (hv l)
    have hd (s : ℝ) : HasDerivAt (fun u => p (γ l u) + inner ℝ h (γ l u))
        (U s - T s - E i s) s := by
      have heq : U s - T s - E i s =
          fderiv ℝ p (γ l s) (v l s) + inner ℝ h (v l s) := by
        change inner ℝ (X (γ l s)) (v l s) - (∑ j, b j * inner ℝ (B j (γ l s)) (v l s)) -
          inner ℝ (H (γ l s) - h) (v l s) = _
        rw [inner_sub_left]
        linarith only [hbal (γ l s) (v l s)]
      rw [heq]
      exact (((hp (γ l s)).hasFDerivAt).comp_hasDerivAt s (hγ l s)).add
        ((innerSL ℝ h).hasFDerivAt.comp_hasDerivAt s (hγ l s))
    have hiUT : IntervalIntegrable (fun s => U s - T s) volume 0 1 :=
      (hU.sub hT).intervalIntegrable _ _
    have hiG : IntervalIntegrable (fun s => U s - T s - E i s) volume 0 1 :=
      ((hU.sub hT).sub hE).intervalIntegrable _ _
    have hzero : (∫ s in (0 : ℝ)..1, U s - T s - E i s) = 0 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s) hiG, hend l, sub_self]
    have hs (J : Finset (Fin k)) :
        (∫ s in (0 : ℝ)..1, ∑ j ∈ J, b j * D j s) =
          ∑ j ∈ J, b j * ∫ s in (0 : ℝ)..1, D j s := by
      induction J using Finset.induction_on with
      | empty => simp
      | @insert j J hj ih =>
        simp only [Finset.sum_insert hj]
        have hj' : IntervalIntegrable (fun s => b j * D j s) volume 0 1 :=
          (continuous_const.mul (hD j)).intervalIntegrable _ _
        have hcJ : Continuous (fun s => ∑ a ∈ J, b a * D a s) := by fun_prop
        rw [intervalIntegral.integral_add hj' (hcJ.intervalIntegrable _ _),
          intervalIntegral.integral_const_mul, ih]
    have hTint : (∫ s in (0 : ℝ)..1, T s) = ∑ j, b j * W (B j) l := hs Finset.univ
    rw [intervalIntegral.integral_sub hiUT (hE.intervalIntegrable _ _),
      intervalIntegral.integral_sub (hU.intervalIntegrable _ _) (hT.intervalIntegrable _ _),
      hTint] at hzero
    change (∫ s in (0 : ℝ)..1, U s) = (∑ j, b j * W (B j) l) +
      ∫ s in (0 : ℝ)..1, E i s
    linarith only [hzero]
  have hcancel : (∑ i, w i * (∑ j, b j * W (B j) (z i))) = 0 := calc
    _ = ∑ j, b j * ∑ i, w i * W (B j) (z i) := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      simp only [mul_left_comm]
    _ = 0 := by simp [hkill]
  have hone : (∑ i, w i * e i) = 1 := by
    simp_rw [hread, mul_add] at hunit
    rwa [Finset.sum_add_distrib, hcancel, zero_add] at hunit
  have hle : 1 ≤ δ * S := calc
    1 = ∑ i, w i * e i := hone.symm
    _ ≤ ∑ i, |w i| * (δ * max (M i) 0) := Finset.sum_le_sum fun i _ =>
      (le_abs_self _).trans (by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hsmall i) (abs_nonneg _))
    _ = δ * S := by simp only [S, Finset.mul_sum, mul_left_comm]
  linarith only [hle, hid, hδ]
```
