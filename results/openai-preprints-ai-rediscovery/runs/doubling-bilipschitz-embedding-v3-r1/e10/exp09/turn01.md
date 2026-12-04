```lean
namespace SpineGlue

-- With w = 1/(16*C), the net mesh is w*r and the bump radius is 4*w*r.
noncomputable def bumpMax {X : Type*} [PseudoMetricSpace X] (w : ℝ) :
    List (ℝ × X) → X → ℝ
  | [], _ => 0
  | z :: L, x => max (4*w*z.1 - dist x z.2) (bumpMax w L x)

theorem bumpMax_move {X : Type*} [PseudoMetricSpace X] (w : ℝ)
    (L : List (ℝ × X)) (x y : X) :
    bumpMax w L x ≤ bumpMax w L y + dist x y := by
  induction L with
  | nil => simpa [bumpMax] using (dist_nonneg : 0 ≤ dist x y)
  | cons z L ih =>
    simp only [bumpMax]
    apply max_le
    · have ht := dist_triangle y x z.2
      rw [dist_comm y x] at ht
      linarith only [ht, le_max_left (4*w*z.1 - dist y z.2) (bumpMax w L y)]
    · linarith only [ih, le_max_right (4*w*z.1 - dist y z.2) (bumpMax w L y)]

theorem bumpMax_ge {X : Type*} [PseudoMetricSpace X] (w : ℝ)
    (L : List (ℝ × X)) (z : ℝ × X) (hz : z ∈ L) (x : X) :
    4*w*z.1 - dist x z.2 ≤ bumpMax w L x := by
  induction L with
  | nil => simp at hz
  | cons t L ih =>
    rcases List.mem_cons.mp hz with he | hm
    · subst z
      exact le_max_left ..
    · exact (ih hm).trans (le_max_right ..)

theorem bumpMax_zero {X : Type*} [PseudoMetricSpace X] (w : ℝ)
    (L : List (ℝ × X)) (y : X) (hout : ∀ z ∈ L, 4*w*z.1 ≤ dist y z.2) :
    bumpMax w L y = 0 := by
  induction L with
  | nil => rfl
  | cons z L ih =>
    have hz := hout z (by simp)
    have ht := ih (fun t hm => hout t (List.mem_cons_of_mem _ hm))
    rw [bumpMax, ht, max_eq_right (sub_nonpos.mpr hz)]

-- L contains the centers of one color and one scale class modulo four.
theorem band_gap {X : Type*} [PseudoMetricSpace X]
    (h : X → ℝ) (hlip : ∀ u v, h u - h v ≤ 2 * dist u v)
    (w r : ℝ) (hw : 0 < w) (hw' : w ≤ 1/32) (hr : 0 < r)
    (x y p : X) (L : List (ℝ × X)) (hp : (r,p) ∈ L)
    (hband : ∀ z ∈ L, 0 < z.1 ∧ z.1/2 ≤ h z.2 ∧ h z.2 ≤ 2*z.1)
    (hclass : ∀ z ∈ L, z.1 ≤ r/16 ∨ z.1 = r ∨ 16*r ≤ z.1)
    (hcolor : ∀ z ∈ L, z.1 = r → z.2 = p ∨ 10*r ≤ dist p z.2)
    (hx : dist x p ≤ w*r)
    (hylo : r/2 ≤ h y) (hyhi : h y ≤ 2*r)
    (hdlo : 16*w*r ≤ dist x y) (hdhi : dist x y ≤ 8*r) :
    3*w*r ≤ bumpMax w L x - bumpMax w L y := by
  have wr := mul_pos hw hr
  have wr' := mul_le_mul_of_nonneg_right hw' hr.le
  have hy0 : bumpMax w L y = 0 := by
    apply bumpMax_zero
    intro z hz
    obtain ⟨hpos, hlo, hhi⟩ := hband z hz
    have wz := mul_le_mul_of_nonneg_right hw' hpos.le
    by_contra! hclose
    rcases hclass z hz with hs | he | hb
    · linarith only [hlip y z.2, hylo, hhi, hs, hclose, wz, hr]
    · rw [he] at hclose
      rcases hcolor z hz he with ep | hfar
      · rw [ep] at hclose
        have ht := dist_triangle x p y
        rw [dist_comm p y] at ht
        linarith only [ht, hdlo, hx, hclose, wr]
      · have ht := dist_triangle p x z.2
        rw [dist_comm p x] at ht
        linarith only [ht, dist_triangle x y z.2, hx, hdhi, hclose, hfar, wr', hr]
    · have ht := hlip z.2 y
      rw [dist_comm z.2 y] at ht
      linarith only [ht, hyhi, hlo, hb, hclose, wz, hr]
  have lower := bumpMax_ge w L (r,p) hp x
  change 4*w*r - dist x p ≤ bumpMax w L x at lower
  rw [hy0, sub_zero]
  linarith only [hx, lower]

end SpineGlue
```
