```lean
noncomputable def dyLeafLin {n : ℕ} (w : Fin n → ℝ) (x : Cube n) : ℝ :=
  ∑ j : Fin n, w j * cubeCoord x j

private theorem dyLeafFlipBack {n : ℕ} (i : Fin n) (x : Cube n) :
    flipAt i (flipAt i x) = x := by
  funext j
  by_cases h : j = i
  · subst j
    simp [flipAt]
  · simp [flipAt, h]

private theorem dyLeafFlipBit {n : ℕ} (i : Fin n) (x : Cube n) :
    cubeCoord (flipAt i x) i = -cubeCoord x i := by
  cases h : x i <;> simp [cubeCoord, flipAt, h]

theorem dyLeafLinFlip {n : ℕ} (w : Fin n → ℝ) (i : Fin n) (x : Cube n) :
    dyLeafLin w (flipAt i x) = dyLeafLin w x - 2 * (w i * cubeCoord x i) := by
  classical
  unfold dyLeafLin
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
    ← Finset.sum_erase_add _ (fun j => w j * cubeCoord x j) (Finset.mem_univ i)]
  have he : (∑ j ∈ Finset.univ.erase i, w j * cubeCoord (flipAt i x) j) =
      ∑ j ∈ Finset.univ.erase i, w j * cubeCoord x j := by
    apply Finset.sum_congr rfl
    intro j hj
    simp [cubeCoord, flipAt, (Finset.mem_erase.mp hj).1]
  rw [he, dyLeafFlipBit]
  ring

-- The discrete integration-by-parts identity also holds for nonsmooth F.
theorem dyLeafStein {n : ℕ} (w : Fin n → ℝ) (F : ℝ → ℝ) :
    (∑ x : Cube n, dyLeafLin w x * F (dyLeafLin w x)) =
      ∑ x : Cube n, ∑ i : Fin n, (w i * cubeCoord x i) / 2 *
        (F (dyLeafLin w x) - F (dyLeafLin w x - 2 * (w i * cubeCoord x i))) := by
  classical
  have one (i : Fin n) :
      (∑ x : Cube n, w i * cubeCoord x i * F (dyLeafLin w x)) =
        ∑ x : Cube n, (w i * cubeCoord x i) / 2 *
          (F (dyLeafLin w x) - F (dyLeafLin w x - 2 * (w i * cubeCoord x i))) := by
    let e : Cube n ≃ Cube n :=
      ⟨flipAt i, flipAt i, dyLeafFlipBack i, dyLeafFlipBack i⟩
    let G (x : Cube n) := w i * cubeCoord x i * F (dyLeafLin w x)
    have h : (∑ x : Cube n, G (flipAt i x)) = ∑ x : Cube n, G x := e.sum_comp G
    have hh : (∑ x : Cube n, (G x + G (flipAt i x))/2) = ∑ x : Cube n, G x := by
      rw [← Finset.sum_div, Finset.sum_add_distrib, h]
      ring
    change (∑ x : Cube n, G x) = _
    rw [← hh]
    apply Finset.sum_congr rfl
    intro x _
    simp only [G, dyLeafFlipBit, dyLeafLinFlip]
    ring
  calc
    _ = ∑ x : Cube n, ∑ i : Fin n, w i * cubeCoord x i * F (dyLeafLin w x) := by
      apply Finset.sum_congr rfl
      intro x _
      exact Finset.sum_mul _ _ _
    _ = _ := by
      rw [Finset.sum_comm, Finset.sum_comm (s := (Finset.univ : Finset (Cube n)))
        (t := (Finset.univ : Finset (Fin n)))]
      exact Finset.sum_congr rfl fun i _ => one i

theorem dyLeafSecond {n : ℕ} (w : Fin n → ℝ) :
    (∑ x : Cube n, (dyLeafLin w x)^2) =
      (Fintype.card (Cube n) : ℝ) * ∑ i : Fin n, (w i)^2 := by
  have h := dyLeafStein w (fun z => z)
  simp only [← sq] at h
  rw [h]
  have localSq (x : Cube n) (i : Fin n) :
      w i * cubeCoord x i / 2 *
        (dyLeafLin w x - (dyLeafLin w x - 2 * (w i * cubeCoord x i))) = (w i)^2 := by
    cases hx : x i <;> simp [cubeCoord, hx] <;> ring
  simp_rw [localSq]
  simp

noncomputable def dyLeafClip (K z : ℝ) : ℝ := max (-3*K) (min (3*K) z)

theorem dyLeafClipStep (K t z u : ℝ) (hK : 0 ≤ K) (hu : |u| ≤ K) :
    (if |z-t| ≤ K then u^2 else 0) ≤
      u/2 * (dyLeafClip K (z-t) - dyLeafClip K ((z-2*u)-t)) := by
  have hm : Monotone (dyLeafClip K) := fun _ _ hab =>
    max_le_max le_rfl (min_le_min le_rfl hab)
  by_cases hz : |z-t| ≤ K
  · rw [if_pos hz]
    obtain ⟨hl, hh⟩ := abs_le.mp hz
    obtain ⟨hul, huh⟩ := abs_le.mp hu
    have uncl (a : ℝ) (ha : -3*K ≤ a) (hb : a ≤ 3*K) : dyLeafClip K a = a := by
      simp [dyLeafClip, min_eq_right hb, max_eq_right ha]
    rw [uncl _ (by linarith) (by linarith), uncl _ (by linarith) (by linarith)]
    linarith only
  · rw [if_neg hz]
    by_cases h : 0 ≤ u
    · exact mul_nonneg (by positivity) (sub_nonneg.mpr (hm (by linarith)))
    · exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (sub_nonpos.mpr (hm (by linarith)))
```
