```lean
namespace CyclicAnnularFold

theorem tent_kernel {G : Type*} [Fintype G] [AddCommGroup G]
    (l : G → ℝ) (hl : ∀ x, 0 ≤ l x)
    (revTri : ∀ y h, |l (y-h) - l y| ≤ l h)
    (u C : ℝ) (hu : 0 < u) (hC : 0 ≤ C)
    (A B : Finset G) (hne : A.Nonempty)
    (innerBall : ∀ y ∈ A, l y ≤ u/2)
    (outerBall : ∀ y, l y < 2*u → y ∈ B)
    (volumeRatio : (B.card : ℝ) ≤ C * A.card) :
    ∃ p : G → ℝ, (∀ y, 0 ≤ p y) ∧ (∑ y, p y) = 1 ∧
      (∀ y, p y ≠ 0 → l y < u) ∧
      ∀ h, l h ≤ u →
        (∀ y, p (y-h) ≠ p y → l y < 2*u) ∧
          (∑ y, |p (y-h) - p y|) ≤ (2*C/u) * l h := by
  classical
  let w (y : G) := max (u - l y) 0
  let Z := ∑ y, w y
  have hw (y : G) : 0 ≤ w y := le_max_right ..
  have van (y : G) (hy : u ≤ l y) : w y = 0 :=
    max_eq_right (sub_nonpos.mpr hy)
  have mass : (A.card : ℝ) * (u/2) ≤ Z := calc
    _ = ∑ _y ∈ A, u/2 := by simp
    _ ≤ ∑ y ∈ A, w y := by
      apply Finset.sum_le_sum
      intro y hy
      exact (show u/2 ≤ u - l y by linarith [innerBall y hy]).trans (le_max_left ..)
    _ ≤ Z := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A)
      (fun y _ _ => hw y)
  have hc : 0 < (A.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hne
  have hZ : 0 < Z := lt_of_lt_of_le (mul_pos hc (by positivity)) mass
  refine ⟨fun y => w y / Z, fun y => div_nonneg (hw y) hZ.le, ?_, ?_, ?_⟩
  · rw [← Finset.sum_div]
    exact div_self hZ.ne'
  · intro y hy
    by_contra! h
    exact hy (by simp [van y h])
  · intro h hh
    have supp (y : G) (hd : w (y-h) ≠ w y) : l y < 2*u := by
      by_contra! hout
      have hb := (abs_le.mp (revTri y h)).1
      exact hd ((van _ (by linarith)).trans (van _ (by linarith)).symm)
    have diff (y : G) : |w (y-h) - w y| ≤ l h := by
      obtain ⟨L, R⟩ := abs_le.mp (revTri y h)
      have N := hl h
      simp only [w, max_def]
      split_ifs <;> exact abs_le.mpr ⟨by linarith, by linarith⟩
    have tv : (∑ y, |w (y-h) - w y|) ≤ (B.card : ℝ) * l h := calc
      _ = ∑ y ∈ B, |w (y-h) - w y| := by
        symm
        apply Finset.sum_subset (Finset.subset_univ B)
        intro y _ hy
        have eqw : w (y-h) = w y := by
          by_contra hd
          exact hy (outerBall y (supp y hd))
        simp [eqw]
      _ ≤ ∑ _y ∈ B, l h := Finset.sum_le_sum (fun y _ => diff y)
      _ = _ := by simp
    constructor
    · intro y hd
      exact supp y (fun he => hd (congrArg (fun t : ℝ => t / Z) he))
    · simp_rw [← sub_div, abs_div, abs_of_pos hZ]
      rw [← Finset.sum_div]
      apply (div_le_iff₀ hZ).mpr
      calc
        _ ≤ (B.card : ℝ) * l h := tv
        _ ≤ (C * A.card) * l h := mul_le_mul_of_nonneg_right volumeRatio (hl h)
        _ = (2*C/u * l h) * ((A.card : ℝ) * (u/2)) := by
          field_simp [hu.ne'] <;> ring
        _ ≤ _ := mul_le_mul_of_nonneg_left mass
          (mul_nonneg (div_nonneg (mul_nonneg (by norm_num) hC) hu.le) (hl h))

variable {G E : Type*} [Fintype G] [AddCommGroup G]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def avg (p : G → ℝ) (F : G → E) (x : G) : E :=
  ∑ y, p y • F (x+y)

private theorem shift_sum {V : Type*} [AddCommMonoid V] (f : G → V) (h : G) :
    (∑ y, f (y+h)) = ∑ y, f y := by
  let e : G ≃ G := ⟨fun y => y+h, fun y => y-h, fun y => by simp, fun y => by simp⟩
  exact e.sum_comp f

private theorem delta (p : G → ℝ) (F : G → E) (x h : G) (M : ℝ)
    (localBound : ∀ y, p (y-h) ≠ p y → dist (F (x+y)) (F x) ≤ M) :
    dist (avg p F (x+h)) (avg p F x) ≤ (∑ y, |p (y-h) - p y|) * M := by
  have reindex : avg p F (x+h) = ∑ y, p (y-h) • F (x+y) := by
    calc
      _ = ∑ y, p ((y+h)-h) • F (x+(y+h)) := by
        simp [avg, add_comm, add_left_comm]
      _ = _ := shift_sum (fun y => p (y-h) • F (x+y)) h
  have mass : (∑ y, (p (y-h) - p y)) = 0 := by
    rw [Finset.sum_sub_distrib, sub_eq_zero]
    simpa only [sub_eq_add_neg] using shift_sum p (-h)
  have id' : avg p F (x+h) - avg p F x =
      ∑ y, (p (y-h) - p y) • (F (x+y) - F x) := by
    simp_rw [smul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_smul, mass, zero_smul, sub_zero, reindex]
    unfold avg
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun y _ => (sub_smul ..).symm
  rw [dist_eq_norm, id', Finset.sum_mul]
  apply (norm_sum_le ..).trans
  apply Finset.sum_le_sum
  intro y _
  rw [norm_smul, Real.norm_eq_abs]
  by_cases he : p (y-h) = p y
  · simp [he]
  · exact mul_le_mul_of_nonneg_left (localBound y he) (abs_nonneg _)

private theorem near_avg (p : G → ℝ) (F : G → E) (x : G) (M : ℝ)
    (hp : ∀ y, 0 ≤ p y) (mass : ∑ y, p y = 1)
    (guard : ∀ y, p y ≠ 0 → dist (F (x+y)) (F x) ≤ M) :
    dist (avg p F x) (F x) ≤ M := by
  have id' : avg p F x - F x = ∑ y, p y • (F (x+y) - F x) := by
    simp only [avg, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, mass, one_smul]
  rw [dist_eq_norm, id']
  calc
    _ ≤ ∑ y, ‖p y • (F (x+y) - F x)‖ := norm_sum_le ..
    _ ≤ ∑ y, p y * M := by
      apply Finset.sum_le_sum
      intro y _
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hp y)]
      by_cases hy : p y = 0
      · simp [hy]
      · exact mul_le_mul_of_nonneg_left (guard y hy) (hp y)
    _ = M := by rw [← Finset.sum_mul, mass, one_mul]

theorem smooth_annulus (l : G → ℝ) (hl : ∀ x, 0 ≤ l x)
    (revTri : ∀ y h, |l (y-h) - l y| ≤ l h)
    (r u C K : ℝ) (hu : 0 < u) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (A B : Finset G) (hne : A.Nonempty)
    (innerBall : ∀ y ∈ A, l y ≤ u/2)
    (outerBall : ∀ y, l y < 2*u → y ∈ B)
    (volumeRatio : (B.card : ℝ) ≤ C * A.card)
    (F : G → E)
    (guard : ∀ x y, l y < 2*u → dist (F (x+y)) (F x) ≤ K*u)
    (net : ∀ h, l h < r → ∃ c, l (h-c) < u ∧
      ∀ x, dist (F (x+c)) (F x) = l c) :
    ∃ p : G → ℝ, (∀ y, 0 ≤ p y) ∧ (∑ y, p y) = 1 ∧
      (∀ x h, l h ≤ u → dist (avg p F (x+h)) (avg p F x) ≤ 2*C*K*l h) ∧
      ∀ x h, l h < r → |dist (avg p F (x+h)) (avg p F x) - l h| ≤ (1+3*K)*u := by
  obtain ⟨p, hp, hm, hs, hd⟩ :=
    tent_kernel l hl revTri u C hu hC A B hne innerBall outerBall volumeRatio
  let Y := avg p F
  have near (x : G) : dist (Y x) (F x) ≤ K*u :=
    near_avg p F x _ hp hm (fun y hy => guard x y (by linarith [hs y hy]))
  refine ⟨p, hp, hm, ?_, ?_⟩
  · intro x h hh
    obtain ⟨hs', htv⟩ := hd h hh
    calc
      _ ≤ (∑ y, |p (y-h) - p y|) * (K*u) :=
        delta p F x h _ (fun y hy => guard x y (hs' y hy))
      _ ≤ (2*C/u * l h) * (K*u) :=
        mul_le_mul_of_nonneg_right htv (mul_nonneg hK hu.le)
      _ = _ := by field_simp [hu.ne'] <;> ring
  · intro x h hh
    obtain ⟨c, hsc, exactC⟩ := net h hh
    have snap := guard (x+c) (h-c) (by linarith : l (h-c) < 2*u)
    rw [show x+c+(h-c) = x+h by abel] at snap
    have rev := revTri h (h-c)
    rw [show h-(h-c) = c by abel] at rev
    obtain ⟨cl, cr⟩ := abs_le.mp rev
    have path (a b c d e : E) : dist a e ≤ dist a b + dist b c + dist c d + dist d e := by
      linarith only [dist_triangle a b e, dist_triangle b c e, dist_triangle c d e]
    have up := path (Y (x+h)) (F (x+h)) (F (x+c)) (F x) (Y x)
    have lo := path (F (x+c)) (F (x+h)) (Y (x+h)) (Y x) (F x)
    rw [dist_comm (F x) (Y x), exactC x] at up
    rw [dist_comm (F (x+c)) (F (x+h)), dist_comm (F (x+h)) (Y (x+h)), exactC x] at lo
    change |dist (Y (x+h)) (Y x) - l h| ≤ _
    exact abs_le.mpr ⟨by linarith only [lo, near x, near (x+h), snap, cl, hsc],
      by linarith only [up, near x, near (x+h), snap, cr, hsc]⟩

end CyclicAnnularFold
```
