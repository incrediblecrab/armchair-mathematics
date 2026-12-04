```lean
namespace BipyramidOverlap

abbrev Slopes := Fin 3 → ℝ

noncomputable def posSum (a : Slopes) : ℝ := ∑ i, max (a i) 0

noncomputable def joint (a b : Slopes) (t s : ℝ) (i : Fin 3) : ℝ :=
  max (max (t*a i) (t*b i)) (max ((t+s)*a i) ((t+s)*b i))

private theorem posSum_strict {a b : Slopes} (hab : ∀ i, b i < a i)
    (hp : ∃ i, 0 < a i) : posSum b < posSum a := by
  obtain ⟨j,hj⟩ := hp
  unfold posSum
  apply Finset.sum_lt_sum (fun i _ =>
    max_le ((hab i).le.trans (le_max_left _ _)) (le_max_right _ _))
  refine ⟨j, Finset.mem_univ _, ?_⟩
  rw [max_eq_left hj.le]
  exact max_lt (hab j) hj

private theorem posSum_balance (a : Slopes) :
    posSum a - posSum (fun i => -a i) = ∑ i, a i := by
  unfold posSum
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rcases le_total 0 (a i) with h | h
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
  · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]

private theorem row_lower (d J : Slopes) (t s : ℝ)
    (h₀ : ∀ i, t*d i ≤ J i) (h₁ : ∀ i, (t+s)*d i ≤ J i) (i : Fin 3) :
    t*d i + s*max (d i) 0 ≤ J i := by
  rcases le_total (d i) 0 with h | h
  · simpa [max_eq_right h] using h₀ i
  · rw [max_eq_left h, ← add_mul]
    exact h₁ i

theorem exterior_peak_strict (a b : Slopes) (h k s : ℝ)
    (hh : 0 < h) (hk : 0 < k) (hhk : h+k=1) (hs : 0 < s)
    (ha : ∑ i, a i = 1/h) (hb : ∑ i, b i = -1/k)
    (hab : ∀ i, b i < a i)
    (hout : (∃ i, a i < 0) ∨ (∃ i, 0 < b i))
    (hR : 0 < 1-s*(h*posSum a+k*posSum b)) :
    let c := h*k*s*(posSum b-posSum a)
    max (1 - ∑ i, joint a b c s i) 0 < 1-s*(h*posSum a+k*posSum b) := by
  let c := h*k*s*(posSum b-posSum a)
  change max (1 - ∑ i, joint a b c s i) 0 < _
  have hpa : ∃ j, 0 < a j := by
    by_contra! he
    have H := Finset.sum_nonpos (s := Finset.univ) (fun i _ => he i)
    rw [ha] at H
    exact (not_lt_of_ge H) (by positivity)
  have hnb : ∃ j, 0 < -b j := by
    by_contra! he
    have H := Finset.sum_nonneg (s := Finset.univ)
      (fun i _ => show 0 ≤ b i by linarith [he i])
    rw [hb] at H
    exact (not_lt_of_ge H) (div_neg_of_neg_of_pos (by norm_num) hk)
  have hpos := posSum_strict hab hpa
  have hneg := posSum_strict (a := fun i => -b i) (b := fun i => -a i)
    (fun i => neg_lt_neg (hab i)) hnb
  have hd : posSum a - posSum b < 1/h+1/k := by
    have H := (posSum_balance a).trans ha
    have K := (posSum_balance b).trans hb
    apply sub_neg.mp
    calc
      posSum a - posSum b - (1/h + 1/k) =
          posSum a - posSum b - (1/h - (-1/k)) := by ring
      _ = posSum (fun i => -a i) - posSum (fun i => -b i) := by
        rw [← H, ← K]; ring
      _ < 0 := sub_neg.mpr hneg
  have hc : c < 0 := mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr hpos)
  have hcs : 0 < c+s := by
    calc
      0 < h*k*s*(1/h+1/k-(posSum a-posSum b)) :=
        mul_pos (by positivity) (sub_pos.mpr hd)
      _ = (h+k)*s+c := by dsimp only [c]; field_simp [hh.ne',hk.ne'] <;> ring
      _ = c+s := by rw [hhk]; ring
  let J := joint a b c s
  have ls (d : Slopes) :
      (∑ i, (c*d i + s*max (d i) 0)) = c*(∑ i, d i) + s*posSum d := by
    rw [Finset.sum_add_distrib, Finset.mul_sum, posSum, Finset.mul_sum]
  have eqA : c*(1/h)+s*posSum a = s*(h*posSum a+k*posSum b) := by
    have E : c*(1/h) = k*s*(posSum b-posSum a) := by
      dsimp only [c]; field_simp [hh.ne'] <;> ring
    rw [E, show h = 1-k by linarith only [hhk]]
    ring
  have eqB : c*(-1/k)+s*posSum b = s*(h*posSum a+k*posSum b) := by
    have E : c*(-1/k) = h*s*(posSum a-posSum b) := by
      dsimp only [c]; field_simp [hk.ne'] <;> ring
    rw [E, show k = 1-h by linarith only [hhk]]
    ring
  have H : s*(h*posSum a+k*posSum b) < ∑ i, J i := by
    rcases hout with ⟨j,hj⟩ | ⟨j,hj⟩
    · rw [← eqA, ← ha, ← ls]
      apply Finset.sum_lt_sum (fun i _ => row_lower a J c s
        (fun i => (le_max_left _ _).trans (le_max_left _ _))
        (fun i => (le_max_left _ _).trans (le_max_right _ _)) i)
      refine ⟨j,Finset.mem_univ _, ?_⟩
      rw [max_eq_right hj.le, mul_zero, add_zero]
      exact (mul_lt_mul_of_neg_left (hab j) hc).trans_le
        ((le_max_right _ _).trans (le_max_left _ _))
    · rw [← eqB, ← hb, ← ls]
      apply Finset.sum_lt_sum (fun i _ => row_lower b J c s
        (fun i => (le_max_right _ _).trans (le_max_left _ _))
        (fun i => (le_max_right _ _).trans (le_max_right _ _)) i)
      refine ⟨j,Finset.mem_univ _, ?_⟩
      rw [max_eq_left hj.le, ← add_mul]
      exact (mul_lt_mul_of_pos_left (hab j) hcs).trans_le
        ((le_max_left _ _).trans (le_max_right _ _))
  exact max_lt (by change 1-(∑ i, J i) < _; linarith only [H]) hR

end BipyramidOverlap
```
