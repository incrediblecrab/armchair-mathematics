```lean
/-- A single target space can be reused across separated distance bands, even
when several bands come from the same observable. The upper bound uses clipped
distances; the lower bound only requires the coarser bands to be inactive. -/
theorem spectral_gap_band_reuse
    {X E I : Type*} [NormedAddCommGroup E]
    (u : I → X → E) (lo hi : I → ℝ)
    (hpos : ∀ i, 0 < lo i) (hwidth : ∀ i, lo i ≤ hi i)
    (hsmall : ∀ i x y, dist (u i x) (u i y) < lo i →
      dist (u i x) (u i y) ≤ lo i / 16)
    (hlarge : ∀ i x y, dist (u i x) (u i y) ≤ 2 * hi i →
      dist (u i x) (u i y) ≤ hi i)
    (L : List I) (hL : L.Pairwise (fun i j => 32 * hi j ≤ lo i)) :
    ∃ F : X → E,
      (∀ x y (r : ℝ), 0 ≤ r →
        (∀ i ∈ L, min (dist (u i x) (u i y)) (hi i) ≤ r) →
        dist (F x) (F y) ≤ 4 * r) ∧
      ∀ i ∈ L, ∀ x y, lo i ≤ dist (u i x) (u i y) →
        dist (u i x) (u i y) ≤ hi i →
        (∀ j ∈ L, 32 * hi i ≤ lo j → dist (u j x) (u j y) < lo j) →
        (3 / 4 : ℝ) * dist (u i x) (u i y) ≤ dist (F x) (F y) := by
  classical
  have anchor (v : X → E) (t : ℝ) (ht : 0 ≤ t)
      (gap : ∀ x y, dist (v x) (v y) ≤ 2 * t → dist (v x) (v y) ≤ t) :
      ∃ p : X → X, (∀ x, dist (v x) (v (p x)) ≤ t) ∧
        ∀ x y, dist (v x) (v y) ≤ t → p x = p y := by
    let R : Setoid X :=
      { r := fun x y => dist (v x) (v y) ≤ t
        iseqv := ⟨fun x => (dist_self (v x)).le.trans ht,
          fun {x y} h => (dist_comm (v y) (v x)).le.trans h,
          fun {x y z} h k => gap x z ((dist_triangle (v x) (v y) (v z)).trans
            (by linarith only [h, k]))⟩ }
    refine ⟨fun x => (Quotient.mk R x).out, ?_, ?_⟩
    · intro x
      have e : Quotient.mk R x = Quotient.mk R (Quotient.mk R x).out :=
        (Quotient.out_eq _).symm
      exact Quotient.exact e
    · intro x y h
      have e : Quotient.mk R x = Quotient.mk R y := Quotient.sound h
      exact congrArg Quotient.out e
  have band (i : I) :
      ∃ w : X → E,
        (∀ x y, dist (u i x) (u i y) < lo i → w x = w y) ∧
        (∀ x y, dist (w x) (w y) ≤
          3 * min (dist (u i x) (u i y)) (hi i)) ∧
        ∀ x y, dist (u i x) (u i y) ≤ hi i →
          dist (u i x) (u i y) - lo i / 8 ≤ dist (w x) (w y) := by
    have hH : 0 ≤ hi i := (hpos i).le.trans (hwidth i)
    obtain ⟨p, hp, hpc⟩ := anchor (u i) (lo i / 16)
      (by linarith only [hpos i])
      (fun x y h => hsmall i x y (by linarith only [h, hpos i]))
    obtain ⟨q, hq, hqc⟩ := anchor (u i) (hi i) hH (hlarge i)
    let w (x : X) := u i (p x) - u i (q x)
    have wz (x y : X) (h : dist (u i x) (u i y) < lo i) : w x = w y := by
      simp only [w, hpc x y (hsmall i x y h), hqc x y (h.le.trans (hwidth i))]
    have within (x y : X) (h : dist (u i x) (u i y) ≤ hi i) :
        dist (w x) (w y) = dist (u i (p x)) (u i (p y)) := by
      simp only [w, dist_eq_norm, hqc x y h]
      congr 1 <;> abel
    have radius (x : X) : ‖w x‖ ≤ hi i + lo i / 16 := by
      change ‖u i (p x) - u i (q x)‖ ≤ _
      rw [← dist_eq_norm]
      have h := hp x
      rw [dist_comm] at h
      linarith only [dist_triangle (u i (p x)) (u i x) (u i (q x)), h, hq x]
    refine ⟨w, wz, ?_, ?_⟩
    · intro x y
      by_cases h : dist (u i x) (u i y) < lo i
      · rw [wz x y h, dist_self]
        exact mul_nonneg (by norm_num) (le_min dist_nonneg hH)
      by_cases k : dist (u i x) (u i y) ≤ hi i
      · rw [within x y k, min_eq_left k]
        have hx := hp x
        rw [dist_comm] at hx
        linarith only [hx, hp y, h, hpos i,
          dist_triangle (u i (p x)) (u i x) (u i (p y)),
          dist_triangle (u i x) (u i y) (u i (p y))]
      · rw [min_eq_right (le_of_not_ge k), dist_eq_norm]
        exact (norm_sub_le _ _).trans (by linarith only [radius x, radius y, hwidth i, hH])
    · intro x y k
      rw [within x y k]
      have hy := hp y
      rw [dist_comm] at hy
      linarith only [hp x, hy,
        dist_triangle (u i x) (u i (p x)) (u i y),
        dist_triangle (u i (p x)) (u i (p y)) (u i y)]
  have sumUpper (a b c d : E) :
      dist (a + b) (c + d) ≤ dist a c + dist b d := by
    simp only [dist_eq_norm]
    calc
      ‖a + b - (c + d)‖ = ‖(a - c) + (b - d)‖ := by congr 1 <;> abel
      _ ≤ _ := norm_add_le _ _
  induction L with
  | nil =>
    refine ⟨fun _ => 0, ?_, by simp⟩
    intro x y r hr _
    simpa only [dist_self] using (show (0 : ℝ) ≤ 4 * r by linarith)
  | cons i L ih =>
    obtain ⟨ho, ht⟩ := List.pairwise_cons.mp hL
    obtain ⟨g, gU, gL⟩ := ih ht
    obtain ⟨w, wz, wU, wL⟩ := band i
    have tail (x y : X) : dist (g x) (g y) ≤ lo i / 8 := by
      have K := gU x y (lo i / 32) (by linarith only [hpos i])
        (fun j hj => (min_le_right _ _).trans (by linarith only [ho j hj]))
      linarith only [K]
    have unchanged (x y : X) (h : dist (u i x) (u i y) < lo i) :
        dist (w x + g x) (w y + g y) = dist (g x) (g y) := by
      rw [wz x y h]
      simp only [dist_eq_norm]
      congr 1 <;> abel
    refine ⟨fun x => w x + g x, ?_, ?_⟩
    · intro x y r hr hall
      by_cases h : dist (u i x) (u i y) < lo i
      · rw [unchanged x y h]
        exact gU x y r hr (fun j hj => hall j (List.mem_cons.mpr (Or.inr hj)))
      · have hk := hall i (by simp)
        have hm : lo i ≤ min (dist (u i x) (u i y)) (hi i) :=
          le_min (le_of_not_gt h) (hwidth i)
        linarith only [sumUpper (w x) (g x) (w y) (g y), wU x y, tail x y, hk, hm, hr]
    · intro j hj x y hl hh inactive
      rcases List.mem_cons.mp hj with he | hj'
      · subst j
        have H := sumUpper (w x + g x) (-(g x)) (w y + g y) (-(g y))
        have B : dist (w x) (w y) ≤
            dist (w x + g x) (w y + g y) + dist (g x) (g y) := by
          simpa using H
        linarith only [B, wL x y hh, tail x y, hl]
      · rw [unchanged x y (inactive i (by simp) (ho j hj'))]
        exact gL j hj' x y hl hh
          (fun k hk => inactive k (List.mem_cons.mpr (Or.inr hk)))
```
