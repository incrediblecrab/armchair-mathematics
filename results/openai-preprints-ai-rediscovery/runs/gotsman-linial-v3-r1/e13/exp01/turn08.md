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
      unfold dyLeafClip
      rw [min_eq_right hb, max_eq_right ha]
    rw [uncl _ (by linarith) (by linarith), uncl _ (by linarith) (by linarith)]
    exact le_of_eq (by ring)
  · rw [if_neg hz]
    by_cases h : 0 ≤ u
    · exact mul_nonneg (by positivity) (sub_nonneg.mpr (hm (by linarith)))
    · exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (sub_nonpos.mpr (hm (by linarith)))

theorem dyLeafWindow {n : ℕ} (w : Fin n → ℝ) (K t r : ℝ)
    (hK : 0 ≤ K) (hw : ∀ i, |w i| ≤ K) (hr : 0 < r)
    (hv : (∑ i, (w i)^2) = r^2) :
    (∑ x : Cube n, if |dyLeafLin w x-t| ≤ K then (1 : ℝ) else 0) * r ≤
      (Fintype.card (Cube n) : ℝ) * (3*K) := by
  classical
  let F (z : ℝ) := dyLeafClip K (z-t)
  have flux :
      (∑ x : Cube n, if |dyLeafLin w x-t| ≤ K then (1 : ℝ) else 0) * r^2 ≤
        ∑ x : Cube n, dyLeafLin w x * F (dyLeafLin w x) := by
    rw [Finset.sum_mul, dyLeafStein]
    apply Finset.sum_le_sum
    intro x _
    have step (i : Fin n) :
        (if |dyLeafLin w x-t| ≤ K then (w i)^2 else 0) ≤
          w i * cubeCoord x i / 2 *
            (F (dyLeafLin w x) - F (dyLeafLin w x - 2*(w i*cubeCoord x i))) := by
      have ha : |w i * cubeCoord x i| ≤ K := by
        cases hx : x i <;> simpa [cubeCoord, hx] using hw i
      have hs : (w i*cubeCoord x i)^2 = (w i)^2 := by
        cases hx : x i <;> simp [cubeCoord, hx]
      simpa only [F, hs] using dyLeafClipStep K t (dyLeafLin w x) _ hK ha
    have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => step i)
    by_cases hx : |dyLeafLin w x-t| ≤ K <;> simpa [hx, hv] using h
  have hab (x : Cube n) : (2*r)*|dyLeafLin w x| ≤ (dyLeafLin w x)^2+r^2 := by
    nlinarith only [sq_nonneg (|dyLeafLin w x|-r), sq_abs (dyLeafLin w x)]
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun x _ => hab x)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, dyLeafSecond, hv] at hs
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
  have mean : (∑ x : Cube n, |dyLeafLin w x|) ≤ (Fintype.card (Cube n) : ℝ)*r := by
    apply (mul_le_mul_iff_of_pos_left (show 0 < 2*r by positivity)).mp
    linarith only [hs]
  have clip (z : ℝ) : |F z| ≤ 3*K := by
    apply abs_le.mpr
    constructor
    · change -(3*K) ≤ max (-3*K) _
      calc
        _ = -3*K := by ring
        _ ≤ _ := le_max_left _ _
    · exact max_le (by linarith) (min_le_left _ _)
  apply (mul_le_mul_iff_of_pos_right hr).mp
  calc
    _ = (∑ x : Cube n, if |dyLeafLin w x-t| ≤ K then (1 : ℝ) else 0) * r^2 := by ring
    _ ≤ _ := flux
    _ ≤ ∑ x : Cube n, |dyLeafLin w x| * (3*K) := by
      apply Finset.sum_le_sum
      intro x _
      calc
        _ ≤ |dyLeafLin w x * F (dyLeafLin w x)| := le_abs_self _
        _ ≤ _ := by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (clip _) (abs_nonneg _)
    _ = (∑ x : Cube n, |dyLeafLin w x|) * (3*K) := (Finset.sum_mul _ _ _).symm
    _ ≤ _ := (mul_le_mul_of_nonneg_right mean (show 0 ≤ 3*K by positivity)).trans_eq (by ring)

-- Mirror the two children of the common ancestor. Conditional on the
-- product of two mirrored spins, their free sign feeds just one of the
-- half-sum and half-difference of the two slopes, never both.
theorem dyMirrorSplit (a b s t : ℝ) (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) :
    ((b*s+a*t) + (a*s+b*t))/2 = (if s*t = 1 then (b+a)*s else 0) ∧
    ((b*s+a*t) - (a*s+b*t))/2 = (if s*t = 1 then 0 else (b-a)*s) := by
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;>
    constructor <;> norm_num <;> ring
```
