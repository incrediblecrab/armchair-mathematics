```lean
noncomputable section

private def vamosMarkedTriples : Finset (Finset (Fin 7)) :=
  ((Finset.univ : Finset (Fin 7)).powersetCard 3).filter fun S =>
    S ≠ {0, 1, 2} ∧ S ≠ {0, 3, 4} ∧ S ≠ {0, 5, 6}

private def vamosUnmarkedQuads : Finset (Finset (Fin 7)) :=
  ((Finset.univ : Finset (Fin 7)).powersetCard 4).filter fun S =>
    S ≠ {1, 2, 3, 4} ∧ S ≠ {1, 2, 5, 6}

def vamosEight : MvPolynomial (Option (Fin 7)) ℝ :=
  (∑ S ∈ vamosUnmarkedQuads, ∏ i ∈ S, MvPolynomial.X (some i)) +
    MvPolynomial.X none * (∑ S ∈ vamosMarkedTriples, ∏ i ∈ S, MvPolynomial.X (some i))

def vamosMarkedPoint (y : Fin 7 → ℝ) (s : ℝ) : Option (Fin 7) → ℝ
  | none => s
  | some i => y i

private def vamosSum (D : Finset (Finset (Fin 7))) (y : Fin 7 → ℝ) : ℝ :=
  ∑ S ∈ D, ∏ i ∈ S, y i

def vamosSlope := vamosSum vamosMarkedTriples
def vamosIntercept := vamosSum vamosUnmarkedQuads

private theorem vamos_cardA (S) (hS : S ∈ vamosMarkedTriples) : S.card = 3 :=
  (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2

private theorem vamos_cardB (S) (hS : S ∈ vamosUnmarkedQuads) : S.card = 4 :=
  (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2

private theorem vamos_scale (D : Finset (Finset (Fin 7))) (k : ℕ)
    (hk : ∀ S ∈ D, S.card = k) (c : ℝ) (y : Fin 7 → ℝ) :
    vamosSum D (fun i => c * y i) = c ^ k * vamosSum D y := by
  simp only [vamosSum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro S hS
  simp [Finset.prod_mul_distrib, hk S hS]

private theorem vamos_sum_pos (D : Finset (Finset (Fin 7))) (hD : D.Nonempty)
    (y : Fin 7 → ℝ) (hy : ∀ i, 0 < y i) : 0 < vamosSum D y :=
  Finset.sum_pos (fun S _ => Finset.prod_pos fun i _ => hy i) hD

private theorem vamos_pos (y : Fin 7 → ℝ) (hy : ∀ i, 0 < y i) :
    0 < vamosSlope y ∧ 0 < vamosIntercept y := by
  constructor
  · exact vamos_sum_pos _ ⟨{1, 2, 3}, by decide⟩ y hy
  · exact vamos_sum_pos _ ⟨{0, 1, 2, 3}, by decide⟩ y hy

private theorem vamos_mono (D : Finset (Finset (Fin 7))) (y z : Fin 7 → ℝ)
    (hy : ∀ i, 0 ≤ y i) (hle : ∀ i, y i ≤ z i) : vamosSum D y ≤ vamosSum D z :=
  Finset.sum_le_sum fun S _ => Finset.prod_le_prod (fun i _ => hy i) (fun i _ => hle i)

private theorem vamos_eval_marked (y : Fin 7 → ℝ) (s : ℝ) :
    MvPolynomial.eval (vamosMarkedPoint y s) vamosEight =
      vamosIntercept y + s * vamosSlope y := by
  simp [vamosEight, vamosIntercept, vamosSlope, vamosSum, vamosMarkedPoint]

private theorem vamos_real_line {ι : Type} (p : MvPolynomial ι ℝ) (x : ι → ℝ) (t : ℝ) :
    Polynomial.aeval (t : ℂ) (linePolynomial p (fun _ => 1) x) =
      ((MvPolynomial.eval (fun i => t - x i) p : ℝ) : ℂ) := by
  unfold linePolynomial
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [MvPolynomial.eval₂_add, map_add, Complex.ofReal_add, hp, hq]
  | mul_X p i hp =>
    simp [MvPolynomial.eval₂_mul, hp]

theorem vamos_marked_line (y : Fin 7 → ℝ) (s r : ℝ) :
    Polynomial.aeval ((-r : ℝ) : ℂ)
        (linePolynomial vamosEight (fun _ => 1) (vamosMarkedPoint y s)) =
      ((vamosIntercept (fun i => y i + r) +
        (s + r) * vamosSlope (fun i => y i + r) : ℝ) : ℂ) := by
  rw [vamos_real_line]
  apply congrArg (fun v : ℝ => (v : ℂ))
  have he : (fun i => -r - vamosMarkedPoint y s i) =
      vamosMarkedPoint (fun i => (-1) * (y i + r)) ((-1) * (s + r)) := by
    funext i
    cases i <;> simp [vamosMarkedPoint] <;> ring
  rw [he, vamos_eval_marked]
  unfold vamosIntercept vamosSlope
  rw [vamos_scale _ 4 vamos_cardB, vamos_scale _ 3 vamos_cardA]
  ring

private theorem vamos_ratio_shift (y : Fin 7 → ℝ)
    (hy : ∀ i, 1 ≤ y i ∧ y i ≤ 4 / 3) (r : ℝ) (hr : 0 ≤ r) :
    vamosIntercept y * vamosSlope (fun i => y i + r) ≤
      vamosIntercept (fun i => y i + r) * vamosSlope y := by
  have hp := vamos_pos y (fun i => lt_of_lt_of_le zero_lt_one (hy i).1)
  have hlo : (1 + 3*r/4)^4 * vamosIntercept y ≤ vamosIntercept (fun i => y i + r) := by
    unfold vamosIntercept
    rw [← vamos_scale _ 4 vamos_cardB]
    apply vamos_mono
    · intro i
      exact mul_nonneg (by positivity) (zero_le_one.trans (hy i).1)
    · intro i
      nlinarith only [mul_nonneg hr (sub_nonneg.mpr (hy i).2)]
  have hhi : vamosSlope (fun i => y i + r) ≤ (1+r)^3 * vamosSlope y := by
    unfold vamosSlope
    rw [← vamos_scale _ 3 vamos_cardA]
    apply vamos_mono
    · intro i
      exact add_nonneg (zero_le_one.trans (hy i).1) hr
    · intro i
      nlinarith only [mul_nonneg hr (sub_nonneg.mpr (hy i).1)]
  have hpow : (1+r)^3 ≤ (1+3*r/4)^4 := by
    nlinarith only [sq_nonneg r, pow_nonneg hr 3, pow_nonneg hr 4]
  calc
    _ ≤ vamosIntercept y * ((1+r)^3 * vamosSlope y) :=
      mul_le_mul_of_nonneg_left hhi hp.2.le
    _ = ((1+r)^3 * vamosIntercept y) * vamosSlope y := by ring
    _ ≤ ((1+3*r/4)^4 * vamosIntercept y) * vamosSlope y :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpow hp.2.le) hp.1.le
    _ ≤ _ := mul_le_mul_of_nonneg_right hlo hp.1.le

/-- An explicit seven-dimensional product patch of the marked Vámos graph.
Only hyperbolicity is assumed; the threshold does not depend on a putative pencil
or on its size, determinant, or normalization. -/
theorem vamos_marked_cone_section
    (hH : IsHyperbolic vamosEight (fun _ => 1))
    (y : Fin 7 → ℝ) (hy : ∀ i, 1 ≤ y i ∧ y i ≤ 4 / 3) (s : ℝ) :
    vamosMarkedPoint y s ∈ hyperbolicityCone vamosEight (fun _ => 1) ↔
      -vamosIntercept y / vamosSlope y ≤ s := by
  let F (r : ℝ) := vamosIntercept (fun i => y i + r) +
    (s + r) * vamosSlope (fun i => y i + r)
  have hp := vamos_pos y (fun i => lt_of_lt_of_le zero_lt_one (hy i).1)
  have hpr (r : ℝ) (hr : 0 ≤ r) := vamos_pos (fun i => y i + r)
    (fun i => add_pos_of_pos_of_nonneg (lt_of_lt_of_le zero_lt_one (hy i).1) hr)
  have hline (r : ℝ) : Polynomial.aeval ((-r : ℝ) : ℂ)
      (linePolynomial vamosEight (fun _ => 1) (vamosMarkedPoint y s)) = (F r : ℂ) :=
    vamos_marked_line y s r
  rw [div_le_iff₀ hp.1]
  constructor
  · intro hK
    by_contra! hlow
    have hF0 : F 0 < 0 := by
      simpa only [F, add_zero] using
        (show vamosIntercept y + s * vamosSlope y < 0 by linarith)
    let R := |s| + 1
    have hR : 0 ≤ R := by dsimp [R]; positivity
    have hSR : 0 ≤ s + R := by dsimp [R]; linarith [neg_abs_le s]
    have hFR : 0 < F R := add_pos_of_pos_of_nonneg (hpr R hR).2
      (mul_nonneg hSR (hpr R hR).1.le)
    have hc : Continuous F := by
      unfold F vamosIntercept vamosSlope vamosSum
      fun_prop
    have hval : (0 : ℝ) ∈ F '' Set.Icc 0 R :=
      intermediate_value_Icc hR hc.continuousOn ⟨hF0.le, hFR.le⟩
    obtain ⟨r, hr, hz⟩ := hval
    have hzero := hline r
    rw [hz, Complex.ofReal_zero] at hzero
    have hn : 0 ≤ -r := by simpa using (hK _ hzero).2
    have he : r = 0 := le_antisymm (by linarith) hr.1
    exact hF0.ne (he ▸ hz)
  · intro hs t ht
    have hi := hH.2.2 _ t ht
    refine ⟨hi, ?_⟩
    by_contra! hneg
    let r := -t.re
    have hr : 0 < r := neg_pos.mpr hneg
    have he : ((-r : ℝ) : ℂ) = t := by
      apply Complex.ext <;> simp [r, hi]
    rw [← he, hline] at ht
    have hz : F r = 0 := by exact_mod_cast ht
    have hcross := vamos_ratio_shift y hy r hr.le
    have h₁ := mul_nonneg (show 0 ≤ vamosIntercept y + s * vamosSlope y by linarith)
      (hpr r hr.le).1.le
    have h₂ := mul_pos hr (mul_pos hp.1 (hpr r hr.le).1)
    have hbad : F r * vamosSlope y = 0 := by rw [hz, zero_mul]
    dsimp only [F] at hbad
    nlinarith only [hbad, hcross, h₁, h₂]

end
```
