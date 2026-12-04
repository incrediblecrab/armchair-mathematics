```lean
namespace BorderSharp

def a {R : Type*} [CommRing R] (u v w q : R) : R :=
  u*v + u*w + u*q + v*w + v*q + w*q

def b {R : Type*} [CommRing R] (u v w q : R) : R :=
  u*v*w + u*v*q + u*w*q + v*w*q

def p {R : Type*} [CommRing R] (u v w q z : R) : R :=
  z * a u v w q + b u v w q

theorem upper_boundary (u v w q : ℝ)
    (ha : a u v w q = 0) (hs : 0 ≤ u+v+w+q) : b u v w q ≤ 0 := by
  let s := u+v+w+q
  have hh : s^2 = u^2+v^2+w^2+q^2 := by
    dsimp [s]
    unfold a at ha
    linear_combination 2 * ha
  have bound (x : ℝ) (hx : x^2 ≤ s^2) : x ≤ s := by
    by_contra! h
    have hs' : 0 ≤ s := hs
    nlinarith [mul_pos (sub_pos.mpr h) (show 0 < x+s by linarith)]
  have hu := bound u (by nlinarith [sq_nonneg v, sq_nonneg w, sq_nonneg q])
  have hv := bound v (by nlinarith [sq_nonneg u, sq_nonneg w, sq_nonneg q])
  have hw := bound w (by nlinarith [sq_nonneg u, sq_nonneg v, sq_nonneg q])
  have hq := bound q (by nlinarith [sq_nonneg u, sq_nonneg v, sq_nonneg w])
  have hid : 3*b u v w q =
      s*a u v w q - (u^2*(s-u)+v^2*(s-v)+w^2*(s-w)+q^2*(s-q)) := by
    unfold s a b
    ring
  rw [ha, mul_zero] at hid
  linarith [mul_nonneg (sq_nonneg u) (sub_nonneg.mpr hu),
    mul_nonneg (sq_nonneg v) (sub_nonneg.mpr hv),
    mul_nonneg (sq_nonneg w) (sub_nonneg.mpr hw),
    mul_nonneg (sq_nonneg q) (sub_nonneg.mpr hq)]

theorem ray_pos_of_no_zero (u v w q z : ℝ)
    (h : ∀ t : ℝ, 0 < t → p (u+t) (v+t) (w+t) (q+t) (z+t) ≠ 0) :
    ∀ t : ℝ, 0 < t → 0 < p (u+t) (v+t) (w+t) (q+t) (z+t) := by
  intro t ht
  let T := t + 1 + |u| + |v| + |w| + |q| + |z|
  have hT : t ≤ T ∧ 0 < u+T ∧ 0 < v+T ∧ 0 < w+T ∧ 0 < q+T ∧ 0 < z+T := by
    dsimp [T]
    repeat' constructor
    all_goals linarith [neg_abs_le u, neg_abs_le v, neg_abs_le w,
      neg_abs_le q, neg_abs_le z, abs_nonneg u, abs_nonneg v,
      abs_nonneg w, abs_nonneg q, abs_nonneg z]
  obtain ⟨htT, hu, hv, hw, hq, hz⟩ := hT
  let F := fun r : ℝ => p (u+r) (v+r) (w+r) (q+r) (z+r)
  have hc : Continuous F := by dsimp [F, p, a, b]; fun_prop
  have hFT : 0 < F T := by dsimp [F, p, a, b]; positivity
  change 0 < F t
  by_contra! hn
  obtain ⟨r, hr, he⟩ := intermediate_value_Icc htT hc.continuousOn
    (show (0 : ℝ) ∈ Set.Icc (F t) (F T) from ⟨hn, hFT.le⟩)
  exact h r (ht.trans_le hr.1) he

theorem derivative_factor_no_cut (u v w q z : ℝ)
    (hp : ∀ t : ℝ, 0 < t → 0 < p (u+t) (v+t) (w+t) (q+t) (z+t)) :
    (0 ≤ u+v+w+q ∧ 0 ≤ a u v w q) ∧
    ∀ t : ℝ, 0 < t →
      0 < (u+t)+(v+t)+(w+t)+(q+t) ∧ 0 < a (u+t) (v+t) (w+t) (q+t) := by
  let μ := (u+v+w+q)/4
  let V := ((u-μ)^2+(v-μ)^2+(w-μ)^2+(q-μ)^2)/12
  let r := Real.sqrt V
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r^2 = V := Real.sq_sqrt (by dsimp [V]; positivity)
  have hs (t : ℝ) : (u+t)+(v+t)+(w+t)+(q+t) = 4*(μ+t) := by dsimp [μ]; ring
  have hf (t : ℝ) : a (u+t) (v+t) (w+t) (q+t) =
      6 * ((t+μ)-r) * ((t+μ)+r) := by
    dsimp [a, V, μ] at hr2 ⊢
    linear_combination 6 * hr2
  have hm : r ≤ μ := by
    by_contra! h
    let m := r-μ
    have ham : a (u+m) (v+m) (w+m) (q+m) = 0 := by rw [hf]; dsimp [m]; ring
    have hsm : 0 ≤ (u+m)+(v+m)+(w+m)+(q+m) := by rw [hs]; dsimp [m]; linarith
    have hbm := upper_boundary _ _ _ _ ham hsm
    have hpm := hp m (sub_pos.mpr h)
    unfold p at hpm
    rw [ham, mul_zero, zero_add] at hpm
    exact (not_lt_of_ge hbm) hpm
  have hμ : 0 ≤ μ := hr.trans hm
  constructor
  · have hs0 := hs 0
    have hf0 := hf 0
    simp only [add_zero, zero_add] at hs0 hf0
    rw [hs0, hf0]
    exact ⟨by positivity, mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hm))
      (add_nonneg hμ hr)⟩
  · intro t ht
    rw [hs, hf]
    exact ⟨by positivity, mul_pos (mul_pos (by norm_num) (by linarith)) (by linarith)⟩

end BorderSharp
```
