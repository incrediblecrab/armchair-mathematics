```lean
namespace BorderCone

def a {R : Type*} [CommRing R] (u v w q : R) : R :=
  u*v + u*w + u*q + v*w + v*q + w*q

def b {R : Type*} [CommRing R] (u v w q : R) : R :=
  u*v*w + u*v*q + u*w*q + v*w*q

def p {R : Type*} [CommRing R] (u v w q z : R) : R :=
  z * a u v w q + b u v w q

noncomputable def A : MvPolynomial (Fin 5) ℝ :=
  a (.X 0) (.X 1) (.X 2) (.X 3)

noncomputable def F : MvPolynomial (Fin 5) ℝ :=
  p (.X 0) (.X 1) (.X 2) (.X 3) (.X 4)

theorem line_A (x : Fin 5 → ℝ) (t : ℂ) :
    Polynomial.aeval t (linePolynomial A (fun _ => 1) x) =
      a (t-x 0) (t-x 1) (t-x 2) (t-x 3) := by
  simp [linePolynomial, A, a]

theorem line_F (x : Fin 5 → ℝ) (t : ℂ) :
    Polynomial.aeval t (linePolynomial F (fun _ => 1) x) =
      p (t-x 0) (t-x 1) (t-x 2) (t-x 3) (t-x 4) := by
  simp [linePolynomial, F, p, a, b]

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

theorem ray_pos (u v w q z : ℝ)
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
  let f := fun r : ℝ => p (u+r) (v+r) (w+r) (q+r) (z+r)
  have hc : Continuous f := by dsimp [f, p, a, b]; fun_prop
  have hFT : 0 < f T := by dsimp [f, p, a, b]; positivity
  change 0 < f t
  by_contra! hn
  obtain ⟨r, hr, he⟩ := intermediate_value_Icc htT hc.continuousOn
    (show (0 : ℝ) ∈ Set.Icc (f t) (f T) from ⟨hn, hFT.le⟩)
  exact h r (ht.trans_le hr.1) he

theorem quad_roots (u v w q z : ℝ)
    (hp : ∀ t : ℝ, 0 < t → 0 < p (u+t) (v+t) (w+t) (q+t) (z+t))
    (t : ℂ) (ht : a (t-u) (t-v) (t-w) (t-q) = 0) :
    t.im = 0 ∧ 0 ≤ t.re := by
  let μ := (u+v+w+q)/4
  let V := ((u-μ)^2+(v-μ)^2+(w-μ)^2+(q-μ)^2)/12
  let r := Real.sqrt V
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r^2 = V := Real.sq_sqrt (by dsimp [V]; positivity)
  have hs (d : ℝ) : (u+d)+(v+d)+(w+d)+(q+d) = 4*(μ+d) := by dsimp [μ]; ring
  have hf (d : ℝ) : a (u+d) (v+d) (w+d) (q+d) =
      6 * ((d+μ)-r) * ((d+μ)+r) := by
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
  have hrc : (r : ℂ)^2 = (V : ℂ) := by exact_mod_cast hr2
  have hfc : a (t-u) (t-v) (t-w) (t-q) =
      6*(t-((μ+r : ℝ) : ℂ))*(t-((μ-r : ℝ) : ℂ)) := by
    dsimp [a, V, μ] at hrc ⊢
    push_cast at hrc ⊢
    linear_combination 6 * hrc
  rw [hfc] at ht
  rcases mul_eq_zero.mp ht with h | h
  · rcases mul_eq_zero.mp h with h | h
    · norm_num at h
    · rw [sub_eq_zero.mp h]
      exact ⟨rfl, add_nonneg (hr.trans hm) hr⟩
  · rw [sub_eq_zero.mp h]
    exact ⟨rfl, sub_nonneg.mpr hm⟩

theorem cone_F_subset_A :
    hyperbolicityCone F (fun _ => 1) ⊆ hyperbolicityCone A (fun _ => 1) := by
  intro x hx t ht
  rw [line_A] at ht
  apply quad_roots _ _ _ _ (x 4) _ t ht
  apply ray_pos
  intro d hd he
  have hc := congrArg Complex.ofReal he
  have he' : Polynomial.aeval (-(d : ℂ)) (linePolynomial F (fun _ => 1) x) = 0 := by
    rw [line_F]
    unfold p a b at hc ⊢
    push_cast at hc
    linear_combination -hc
  have hle : d ≤ 0 := by simpa using (hx (-(d : ℂ)) he').2
  exact (not_le_of_gt hd) hle

theorem derivative_power_no_cut (n : ℕ) :
    hyperbolicityCone (A ^ n * F) (fun _ => 1) = hyperbolicityCone F (fun _ => 1) := by
  ext x
  let h := MvPolynomial.eval₂Hom Polynomial.C
    (fun i : Fin 5 => Polynomial.C (1 : ℝ) * Polynomial.X - Polynomial.C (x i))
  have he (t : ℂ) : Polynomial.aeval t (linePolynomial (A^n*F) (fun _ => 1) x) =
      (Polynomial.aeval t (linePolynomial A (fun _ => 1) x))^n *
        Polynomial.aeval t (linePolynomial F (fun _ => 1) x) := by
    change Polynomial.aeval t (h (A^n*F)) = (Polynomial.aeval t (h A))^n * Polynomial.aeval t (h F)
    simp only [map_mul, map_pow]
  constructor
  · intro hx t ht
    apply hx t
    rw [he, ht, mul_zero]
  · intro hx t ht
    rw [he] at ht
    rcases mul_eq_zero.mp ht with ha | hf
    · exact cone_F_subset_A hx t (eq_zero_of_pow_eq_zero ha)
    · exact hx t hf

end BorderCone
```
