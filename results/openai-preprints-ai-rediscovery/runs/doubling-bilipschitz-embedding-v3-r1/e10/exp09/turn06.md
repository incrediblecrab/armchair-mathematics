```lean
namespace SpineGlue

private noncomputable def peaks {X : Type*} [PseudoMetricSpace X]
    (w : ℝ) (h : X → ℝ) : List X → X → ℝ
  | [], _ => 0
  | p :: ps, x => max (4*w*h p - dist x p) (peaks w h ps x)

private theorem peaks_move {X : Type*} [PseudoMetricSpace X] (w : ℝ)
    (h : X → ℝ) (ps : List X) (x y : X) :
    peaks w h ps x ≤ peaks w h ps y + dist x y := by
  induction ps with
  | nil => simpa [peaks] using (dist_nonneg : 0 ≤ dist x y)
  | cons p ps ih =>
    simp only [peaks]
    apply max_le
    · have ht := dist_triangle y x p
      rw [dist_comm y x] at ht
      linarith only [ht, le_max_left (4*w*h p - dist y p) (peaks w h ps y)]
    · linarith only [ih, le_max_right (4*w*h p - dist y p) (peaks w h ps y)]

private theorem peaks_ge {X : Type*} [PseudoMetricSpace X] (w : ℝ)
    (h : X → ℝ) (ps : List X) (p : X) (hp : p ∈ ps) (x : X) :
    4*w*h p - dist x p ≤ peaks w h ps x := by
  induction ps with
  | nil => simp at hp
  | cons q ps ih =>
    rcases List.mem_cons.mp hp with he | hm
    · subst p
      exact le_max_left ..
    · exact (ih hm).trans (le_max_right ..)

private theorem peaks_zero {X : Type*} [PseudoMetricSpace X] (w : ℝ)
    (h : X → ℝ) (ps : List X) (y : X) (hout : ∀ q ∈ ps, 4*w*h q ≤ dist y q) :
    peaks w h ps y = 0 := by
  induction ps with
  | nil => rfl
  | cons q ps ih =>
    have hz := hout q (by simp)
    have ht := ih (fun p hm => hout p (List.mem_cons_of_mem _ hm))
    rw [peaks, ht, max_eq_right (sub_nonpos.mpr hz)]

theorem adaptive_detector {X : Type*} [PseudoMetricSpace X]
    (h : X → ℝ) (hlip : ∀ x y, h x - h y ≤ 2 * dist x y)
    (w : ℝ) (hw : 0 < w) (hsmall : w ≤ 1/32)
    (N : Finset X) (B : ℕ) (col : X → ℕ)
    (hpos : ∀ p ∈ N, 0 < h p)
    (cover : ∀ x, 0 < h x → ∃ p ∈ N, dist x p ≤ w*h x)
    (range_col : ∀ p ∈ N, col p < B)
    (color : ∀ p ∈ N, ∀ q ∈ N, col p = col q →
      (h p ≤ 8*h q ∧ h q ≤ 8*h p ∧ dist p q < 20*h p ∧ dist p q < 20*h q) → p = q) :
    ∃ u : X → (Fin B → ℝ), (∀ x y, dist (u x) (u y) ≤ dist x y) ∧
      ∀ x y, 0 < h x → h y ≤ h x → h x ≤ 2*h y →
        16*w*h x ≤ dist x y → dist x y ≤ 4*h x →
        w * dist x y ≤ 2 * dist (u x) (u y) := by
  classical
  let sites (t : Fin B) := (N.filter (fun p => col p = t.val)).toList
  have mem (q : X) (t : Fin B) : q ∈ sites t ↔ q ∈ N ∧ col q = t.val := by
    simp [sites]
  let u (x : X) (t : Fin B) := peaks w h (sites t) x
  refine ⟨u, ?_, ?_⟩
  · intro x y
    apply (dist_pi_le_iff dist_nonneg).mpr
    intro t
    rw [Real.dist_eq]
    have H := peaks_move w h (sites t) x y
    have K := peaks_move w h (sites t) y x
    rw [dist_comm y x] at K
    change |peaks w h (sites t) x - peaks w h (sites t) y| ≤ dist x y
    exact abs_le.mpr ⟨by linarith only [K], by linarith only [H]⟩
  intro x y hx hy hcomp hdlo hdhi
  obtain ⟨p, hp, hnear⟩ := cover x hx
  let t : Fin B := ⟨col p, range_col p hp⟩
  have hpt : p ∈ sites t := (mem p t).mpr ⟨hp, rfl⟩
  have wx := mul_le_mul_of_nonneg_right hsmall hx.le
  have hpup := hlip p x
  rw [dist_comm p x] at hpup
  have pl : 3*h x/4 ≤ h p := by linarith only [hlip x p, hnear, wx, hx]
  have pu : h p ≤ 2*h x := by linarith only [hpup, hnear, wx, hx]
  have zeroY : u y t = 0 := by
    apply peaks_zero
    intro q hqt
    obtain ⟨hq, hcol⟩ := (mem q t).mp hqt
    have wq := mul_le_mul_of_nonneg_right hsmall (hpos q hq).le
    by_contra! close
    have hqy := hlip q y
    rw [dist_comm q y] at hqy
    have ql : h x ≤ 3*h q := by
      linarith only [hlip y q, close, wq, hcomp, hpos q hq]
    have qu : h q ≤ 2*h x := by linarith only [hqy, close, wq, hy, hx]
    have tri := dist_triangle p x q
    rw [dist_comm p x] at tri
    have dpq : dist p q ≤ 5*h x := by
      linarith only [tri, dist_triangle x y q, hnear, wx, hdhi, close, wq, qu, hx]
    have epq : p = q := color p hp q hq hcol.symm
      ⟨by linarith only [pu, ql, hx], by linarith only [qu, pl, hx],
       by linarith only [dpq, pl, hx], by linarith only [dpq, ql, hx]⟩
    subst q
    have ht := dist_triangle x p y
    rw [dist_comm p y] at ht
    linarith only [ht, hnear, close, hdlo, mul_le_mul_of_nonneg_left pu hw.le,
      mul_pos hw hx]
  have large := peaks_ge w h (sites t) p hpt x
  change 4*w*h p - dist x p ≤ u x t at large
  have coord : dist (u x t) (u y t) ≤ dist (u x) (u y) := by
    exact dist_le_pi_dist (u x) (u y) t
  rw [Real.dist_eq, zeroY, sub_zero] at coord
  linarith only [le_abs_self (u x t), coord, large, hnear,
    mul_le_mul_of_nonneg_left pl hw.le, mul_le_mul_of_nonneg_left hdhi hw.le]

end SpineGlue
```
