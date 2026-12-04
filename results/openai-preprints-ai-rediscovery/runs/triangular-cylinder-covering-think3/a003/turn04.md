```lean
noncomputable def medianFrameDet (p q u : Space) : ℝ :=
  Matrix.det (![fun i => p i, fun i => q i, fun i => u i] : Matrix (Fin 3) (Fin 3) ℝ)

private theorem medianFrameDet_expand (p q u : Space) :
    medianFrameDet p q u =
      (p 1 * q 2 - p 2 * q 1) * u 0 +
      (p 2 * q 0 - p 0 * q 2) * u 1 +
      (p 0 * q 1 - p 1 * q 0) * u 2 := by
  simp [medianFrameDet, Matrix.det_fin_three] <;> ring

private theorem medianFrameDet_coordinates (X Y H : Space) (e f r s t : ℝ) :
    medianFrameDet ((-e) • X + f • Y + (1 : ℝ) • H)
      ((-(3/2 : ℝ)*e) • X + (-(1/2 : ℝ)*f) • Y + (1/2 : ℝ) • H)
      (r • X + s • Y + t • H) =
      (f*r - e*s + 2*e*f*t) * medianFrameDet X Y H := by
  have coord (a b c : ℝ) (i : Fin 3) :
      (a • X + b • Y + c • H) i = a * X i + b * Y i + c * H i := rfl
  simp only [medianFrameDet_expand, coord]
  ring

theorem affine_tetra_median_determinant
    {K : Set Space} (hK : Convex ℝ K) (o X Y H : Space)
    (hx : ∀ e : ℝ, |e| = 1 → o + e • X ∈ K)
    (hy : ∀ f : ℝ, |f| = 1 → o + H + f • Y ∈ K)
    (a b k : ℝ) (ha : |a| = 1) (hb : |b| = 1) (hk : |k| = 1) :
    ∃ x p q : Space, x ∈ K ∧ x+p ∈ K ∧ x+q ∈ K ∧
      ∀ r s t : ℝ, |medianFrameDet p q (r • X + s • Y + t • H)| =
        |medianFrameDet X Y H| * |a*r + b*s + 2*k*t| := by
  let e := a*k
  let f := -(b*k)
  have he : |e| = 1 := by simp [e, abs_mul, ha, hk]
  have hf : |f| = 1 := by simp [f, abs_mul, hb, hk]
  let x := o + e • X
  let p := (-e) • X + f • Y + (1 : ℝ) • H
  let q := (-(3/2 : ℝ)*e) • X + (-(1/2 : ℝ)*f) • Y + (1/2 : ℝ) • H
  have hp : x+p = o+H+f • Y := by dsimp only [x,p]; module
  have hq : x+q =
      (1/2 : ℝ) • (o + (-e) • X) + (1/2 : ℝ) • (o+H+(-f) • Y) := by
    dsimp only [x,q]
    module
  refine ⟨x,p,q,hx e he,hp.symm ▸ hy f hf,?_,?_⟩
  · rw [hq]
    exact hK (hx (-e) (by simpa using he)) (hy (-f) (by simpa using hf))
      (by norm_num) (by norm_num) (by norm_num)
  · intro r s t
    have ha₂ : a^2 = 1 := by simpa only [ha, one_pow] using (sq_abs a).symm
    have hb₂ : b^2 = 1 := by simpa only [hb, one_pow] using (sq_abs b).symm
    have hcoeff : f*r - e*s + 2*e*f*t = (-(a*b*k)) * (a*r+b*s+2*k*t) := by
      dsimp only [e,f]
      linear_combination b*k*r * ha₂ + a*k*s * hb₂
    calc
      _ = |(f*r - e*s + 2*e*f*t) * medianFrameDet X Y H| :=
        congrArg abs (medianFrameDet_coordinates X Y H e f r s t)
      _ = _ := by rw [hcoeff]; simp [abs_mul, ha, hb, hk, mul_comm]

set_option maxHeartbeats 1600000 in
theorem opposite_edges_midpoint_and_oblique_common_sheet
    {K : Set Space} (hK : Convex ℝ K) (o X Y H : Space)
    (hx : ∀ e : ℝ, |e| = 1 → o + e • X ∈ K)
    (hy : ∀ f : ℝ, |f| = 1 → o + H + f • Y ∈ K)
    {D : ℝ} (hD : 0 < D) (hdiam : ∀ x ∈ K, ∀ y ∈ K, ‖x-y‖ ≤ D)
    (R S T : ℝ) :
    ∃ x p q : Space, x ∈ K ∧ x+p ∈ K ∧ x+q ∈ K ∧
      ∀ r s t : ℝ, ‖r • X + s • Y + t • H‖ = 1 →
        ((s = 0 ∧ t = 0) ∨ (r = 0 ∧ t = 0) ∨ (r = 0 ∧ s = 0) ∨
          ∃ w : ℝ, r = w*R ∧ s = w*S ∧ t = w*T) →
        2 * |medianFrameDet X Y H| / D ≤
          |medianFrameDet p q (r • X + s • Y + t • H)| := by
  have signChoice (v : ℝ) : ∃ a : ℝ, |a| = 1 ∧ a*v = |v| := by
    rcases le_total 0 v with hv | hv
    · exact ⟨1, by norm_num, by simp [abs_of_nonneg hv]⟩
    · exact ⟨-1, by norm_num, by simp [abs_of_nonpos hv]⟩
  obtain ⟨a, ha, haR⟩ := signChoice R
  obtain ⟨b, hb, hbS⟩ := signChoice S
  obtain ⟨k, hk, hkT⟩ := signChoice T
  obtain ⟨x,p,q,hx',hp,hq,hdet⟩ :=
    affine_tetra_median_determinant hK o X Y H hx hy a b k ha hb hk
  have center (v Z : Space) (h : ∀ e : ℝ, |e| = 1 → v + e • Z ∈ K) : v ∈ K := by
    have hm := hK (h 1 (by norm_num)) (h (-1) (by norm_num))
      (show (0 : ℝ) ≤ 1/2 by norm_num) (show (0 : ℝ) ≤ 1/2 by norm_num) (by norm_num)
    have heq : (1/2 : ℝ) • (v + (1 : ℝ) • Z) +
        (1/2 : ℝ) • (v + (-1 : ℝ) • Z) = v := by module
    rwa [heq] at hm
  have side (v Z : Space) (h : ∀ e : ℝ, |e| = 1 → v + e • Z ∈ K) : 2*‖Z‖ ≤ D := by
    have hh := hdiam _ (h 1 (by norm_num)) _ (h (-1) (by norm_num))
    have heq : (v + (1 : ℝ) • Z) - (v + (-1 : ℝ) • Z) = (2 : ℝ) • Z := by module
    simpa only [heq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      using hh
  have hX := side o X hx
  have hY := side (o+H) Y hy
  have hH : ‖H‖ ≤ D := by
    simpa using hdiam _ (center (o+H) Y hy) _ (center o X hx)
  refine ⟨x,p,q,hx',hp,hq,?_⟩
  intro r s t hunit hmenu
  have hprice : |a*r+b*s+2*k*t| = |r|+|s|+2*|t| := by
    rcases hmenu with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨w,rfl,rfl,rfl⟩
    · simp [abs_mul, ha]
    · simp [abs_mul, hb]
    · simp [abs_mul, hk]
    · have heq : a*(w*R)+b*(w*S)+2*k*(w*T) = w*(|R|+|S|+2*|T|) := by
        rw [← haR, ← hbS, ← hkT]
        ring
      rw [heq]
      simp only [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ |R|+|S|+2*|T| by positivity)]
      ring
  have hn : 2 * ‖r • X + s • Y + t • H‖ ≤ D * (|r|+|s|+2*|t|) := by
    have h₁ := norm_add_le (r • X) (s • Y)
    have h₂ := norm_add_le (r • X + s • Y) (t • H)
    simp only [norm_smul, Real.norm_eq_abs] at h₁ h₂
    nlinarith only [h₁, h₂, mul_le_mul_of_nonneg_left hX (abs_nonneg r),
      mul_le_mul_of_nonneg_left hY (abs_nonneg s), mul_le_mul_of_nonneg_left hH (abs_nonneg t)]
  rw [hunit, mul_one] at hn
  rw [hdet, hprice, div_le_iff₀ hD]
  nlinarith only [mul_le_mul_of_nonneg_left hn (abs_nonneg (medianFrameDet X Y H))]
```
