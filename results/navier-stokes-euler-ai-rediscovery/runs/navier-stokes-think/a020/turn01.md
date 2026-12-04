```lean
open Metric

/-- A certificate for correcting a trial `w` for the quadratic mild equation.
`A` need only approximate a right inverse of the linearization at `w`.
The quadratic test bounds the symmetrized interaction after applying `A`,
so it does not require bounding the two interaction orders separately. -/
theorem right_preconditioned_mild_certificate
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (B : X →L[ℝ] X →L[ℝ] X) (A : X →L[ℝ] X) (g w : X)
    {q k r : ℝ} (hq : 0 ≤ q) (hk : 0 ≤ k) (hr : 0 ≤ r)
    (hlinear : ∀ y : X,
      ‖y - (A y + B w (A y) + B (A y) w)‖ ≤ q * ‖y‖)
    (hsym : ∀ s t : X,
      ‖B (A s) (A t) + B (A t) (A s)‖ ≤ 2 * k * ‖s‖ * ‖t‖)
    (hrad : ‖g - (w + B w w)‖ + q * r + k * r ^ 2 ≤ r)
    (hlt : q + 2 * k * r < 1) :
    ∃ v : X, v + B v v = g ∧ ‖v - w‖ ≤ ‖A‖ * r := by
  let d := g - (w + B w w)
  let D : X → X := fun y => y - (A y + B w (A y) + B (A y) w)
  let Q : X → X := fun y => B (A y) (A y)
  let F : X → X := fun y => d + D y - Q y
  have hD (y : X) : ‖D y‖ ≤ q * ‖y‖ := hlinear y
  have hpolar (s t : X) :
      ‖Q s - Q t‖ ≤ k * ‖s + t‖ * ‖s - t‖ := by
    have heq :
        B (A (s + t)) (A (s - t)) + B (A (s - t)) (A (s + t)) =
          (2 : ℝ) • (Q s - Q t) := by
      simp only [Q, map_add, map_sub, ContinuousLinearMap.add_apply,
        ContinuousLinearMap.sub_apply, two_smul] <;> abel
    have h := hsym (s + t) (s - t)
    rw [heq, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at h
    linarith only [h]
  have hQ (y : X) : ‖Q y‖ ≤ k * ‖y‖ ^ 2 := by
    simpa [Q, pow_two, mul_assoc] using hpolar y 0
  have hball (y : X) (hy : ‖y‖ ≤ r) : ‖F y‖ ≤ r := calc
    ‖F y‖ ≤ ‖d + D y‖ + ‖Q y‖ := norm_sub_le _ _
    _ ≤ (‖d‖ + ‖D y‖) + ‖Q y‖ := add_le_add_right (norm_add_le _ _) _
    _ ≤ ‖d‖ + q * ‖y‖ + k * ‖y‖ ^ 2 :=
      add_le_add (add_le_add_left (hD y) _) (hQ y)
    _ ≤ ‖d‖ + q * r + k * r ^ 2 :=
      add_le_add (add_le_add_left (mul_le_mul_of_nonneg_left hy hq) _)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg y) hy 2) hk)
    _ ≤ r := hrad
  have hdiff (s t : X) : F s - F t = D (s - t) - (Q s - Q t) := by
    simp only [F, D, map_sub, ContinuousLinearMap.sub_apply] <;> abel
  have hlip (s t : X) (hs : ‖s‖ ≤ r) (ht : ‖t‖ ≤ r) :
      ‖F s - F t‖ ≤ (q + 2 * k * r) * ‖s - t‖ := calc
    ‖F s - F t‖ ≤ ‖D (s - t)‖ + ‖Q s - Q t‖ := by
      rw [hdiff]; exact norm_sub_le _ _
    _ ≤ q * ‖s - t‖ + k * ‖s + t‖ * ‖s - t‖ :=
      add_le_add (hD _) (hpolar s t)
    _ ≤ q * ‖s - t‖ + k * (r + r) * ‖s - t‖ :=
      add_le_add_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left ((norm_add_le s t).trans (add_le_add hs ht)) hk)
        (norm_nonneg _)) _
    _ = _ := by ring
  let S := ↥(Metric.closedBall (0 : X) r)
  letI : CompleteSpace S := isClosed_closedBall.completeSpace_coe
  letI : Inhabited S := ⟨⟨0, Metric.mem_closedBall.mpr (by simpa using hr)⟩⟩
  have hb (s : S) : ‖s.val‖ ≤ r := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using s.property
  let G (s : S) : S :=
    ⟨F s.val, Metric.mem_closedBall.mpr (by simpa using hball s.val (hb s))⟩
  let c : NNReal := ⟨q + 2 * k * r, by positivity⟩
  have hcon : ContractingWith c G := by
    refine ⟨show c < 1 from hlt, ?_⟩
    apply LipschitzWith.of_dist_le_mul
    intro s t
    change dist (F s.val) (F t.val) ≤ (q + 2 * k * r) * dist s.val t.val
    simpa only [dist_eq_norm] using hlip s.val t.val (hb s) (hb t)
  obtain ⟨s, hs⟩ : ∃ s : S, G s = s := by
    first
    | exact ⟨_, hcon.fixedPoint_isFixedPt⟩
    | exact ⟨_, ContractingWith.fixedPoint_isFixedPt G hcon⟩
    | exact hcon.exists_fixedPoint
    | exact?
  have hroot : F s.val = s.val := congrArg (fun a : S => a.val) hs
  have hid (y : X) :
      F y - y = g - ((w + A y) + B (w + A y) (w + A y)) := by
    simp only [F, d, D, Q, map_add, ContinuousLinearMap.add_apply] <;> abel
  have hz := hid s.val
  rw [hroot, sub_self] at hz
  refine ⟨w + A s.val, (sub_eq_zero.mp hz.symm).symm, ?_⟩
  simpa using (A.le_opNorm s.val).trans
    (mul_le_mul_of_nonneg_left (hb s) (norm_nonneg A))
```
