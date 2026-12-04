```lean
noncomputable def foldedBoxLower : ℕ → ℝ
  | 0 => 23104993115
  | 1 => 7434519857
  | 2 => 5766957256
  | 3 => 5304253442
  | 4 => 5141862640
  | 5 => 5080619044
  | _ => 5058128463

noncomputable def foldedBoxGram (h : ℕ → ℝ) (x y z t : ℝ) : ℝ :=
  h 0*x^2 + 2*h 1*x*y + h 2*(y^2+2*x*z) + 2*h 3*(x*t+y*z) +
  h 4*(z^2+2*y*t) + 2*h 5*z*t + h 6*t^2

set_option maxHeartbeats 2000000 in
theorem folded_box_coercive {h : ℕ → ℝ}
    (hh : ∀ i < 7, foldedBoxLower i ≤ h i ∧ h i ≤ foldedBoxLower i + 1)
    (x y z t : ℝ) :
    1000000*(x^2+y^2+z^2+t^2) ≤ foldedBoxGram h x y z t := by
  let e (i : ℕ) := h i - foldedBoxLower i
  have he (i : ℕ) (hi : i < 7) : 0 ≤ e i ∧ e i ≤ 1 := by
    dsimp only [e]
    obtain ⟨hl, hu⟩ := hh i hi
    constructor <;> linarith only [hl, hu]
  have hc (i : ℕ) (hi : i < 7) (a b : ℝ) :
      0 ≤ a^2+b^2+2*e i*a*b := by
    obtain ⟨hl,hu⟩ := he i hi
    linarith only [mul_nonneg hl (sq_nonneg (a+b)),
      mul_nonneg (sub_nonneg.mpr hu) (add_nonneg (sq_nonneg a) (sq_nonneg b))]
  have herr : 0 ≤ foldedBoxGram e x y z t + 3*(x^2+y^2+z^2+t^2) := by
    dsimp only [foldedBoxGram]
    linarith only [hc 1 (by decide) x y, hc 2 (by decide) x z, hc 3 (by decide) x t,
      hc 3 (by decide) y z, hc 4 (by decide) y t, hc 5 (by decide) z t,
      mul_nonneg (he 0 (by decide)).1 (sq_nonneg x),
      mul_nonneg (he 2 (by decide)).1 (sq_nonneg y),
      mul_nonneg (he 4 (by decide)).1 (sq_nonneg z),
      mul_nonneg (he 6 (by decide)).1 (sq_nonneg t)]
  have hbase : 0 ≤ foldedBoxGram foldedBoxLower x y z t - 1000003*(x^2+y^2+z^2+t^2) := by
    calc
      (0 : ℝ) ≤
          (23103993112*x + 7434519857*y + 5766957256*z + 5304253442*t)^2 / 23103993112 +
          (77944551153271140887*y + 79674876754068059112*z + 79362981476300537886*t)^2 /
            1800830372963108095321629570344 +
          (13740984583963472858804284171*z + 19123103121167568425821105840*t)^2 /
            1071034875801051076474946855988594318532524999677 +
          (5309883837515617747446244122632384 / 13740984583963472858804284171)*t^2 := by
        positivity
      _ = _ := by norm_num [foldedBoxGram, foldedBoxLower] <;> ring
  have hadd : foldedBoxGram h x y z t =
      foldedBoxGram foldedBoxLower x y z t + foldedBoxGram e x y z t := by
    dsimp only [foldedBoxGram, e]
    ring
  rw [hadd]
  linarith only [hbase, herr]

set_option maxHeartbeats 2000000 in
theorem folded_box_uniform_filter (m : ℕ → ℝ)
    (hh : ∀ i < 7, foldedBoxLower i ≤ 10^12 * 200^i * m i ∧
      10^12 * 200^i * m i ≤ foldedBoxLower i + 1) (a b : ℝ) :
    let f := fun j : ℕ =>
      m j + 2*a*m (j+1) + (a^2+2*b)*m (j+2) + 2*a*b*m (j+3) + b^2*m (j+4)
    1 / 40000000000000000 ≤ f 0 * f 2 - (f 1)^2 := by
  let f (j : ℕ) :=
    m j + 2*a*m (j+1) + (a^2+2*b)*m (j+2) + 2*a*b*m (j+3) + b^2*m (j+4)
  change 1 / 40000000000000000 ≤ f 0 * f 2 - (f 1)^2
  let h (i : ℕ) := (10:ℝ)^12 * 200^i * m i
  have hQ (u w : ℝ) :
      1000000*(u^2+((a*u+w)/200)^2+((b*u+a*w)/40000)^2+(b*w/8000000)^2) ≤
      10^12*(u^2*f 0+2*u*w*f 1+w^2*f 2) :=
    (folded_box_coercive (h := h) hh u ((a*u+w)/200)
      ((b*u+a*w)/40000) (b*w/8000000)).trans_eq (by
        norm_num [foldedBoxGram, h, f] <;> ring)
  have hC : 1 / 40000000000 ≤ f 2 := by
    linarith only [hQ 0 1, sq_nonneg (a/40000), sq_nonneg (b/8000000)]
  have hpos : 0 < f 2 :=
    lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 40000000000) hC
  have hu (u w : ℝ) : u^2 / 1000000 ≤ u^2*f 0+2*u*w*f 1+w^2*f 2 := by
    linarith only [hQ u w, sq_nonneg ((a*u+w)/200),
      sq_nonneg ((b*u+a*w)/40000), sq_nonneg (b*w/8000000)]
  have hd : f 2 / 1000000 ≤ f 0*f 2-(f 1)^2 := by
    apply (mul_le_mul_iff_right₀ hpos).mp
    linarith only [hu (f 2) (-(f 1))]
  linarith only [hd, hC]
```
