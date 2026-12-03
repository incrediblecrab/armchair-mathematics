```lean
noncomputable def pairDiskArg (T : ℝ) (u : ℂ) : ℂ :=
  ((1 / 2 : ℝ) : ℂ) + Complex.I * ((T : ℂ) + u)

noncomputable def pairDiskXi (T : ℝ) (u : ℂ) : ℂ :=
  let s := pairDiskArg T u
  (s * (s - 1) / 2) * completedRiemannZeta s

theorem pairDiskArg_re (T : ℝ) (u : ℂ) :
    (pairDiskArg T u).re = 1 / 2 - u.im := by
  simp [pairDiskArg, Complex.add_re, Complex.mul_re, Complex.add_im, sub_eq_add_neg]

theorem notP_of_pairDiskXi_zero {T : ℝ} {u : ℂ}
    (hu : ‖u‖ < 1 / 2) (hi : u.im ≠ 0) (hz : pairDiskXi T u = 0) : ¬ P := by
  let s := pairDiskArg T u
  have hre : s.re = 1 / 2 - u.im := pairDiskArg_re T u
  have hab := abs_lt.mp ((Complex.abs_im_le_norm u).trans_lt hu)
  have hlo : 0 < s.re := by linarith [hab.2]
  have hhi : s.re < 1 := by linarith [hab.1]
  have hs : s ≠ 0 := by
    intro he
    simpa [he] using hlo
  have h1 : s ≠ 1 := by
    intro he
    simpa [he] using hhi
  change (s * (s - 1) / 2) * completedRiemannZeta s = 0 at hz
  have hc : completedRiemannZeta s = 0 :=
    (mul_eq_zero.mp hz).resolve_left
      (div_ne_zero (mul_ne_zero hs (sub_ne_zero.mpr h1)) (by norm_num))
  have hzeta : riemannZeta s = 0 := by
    rw [riemannZeta_def_of_ne_zero hs, hc, zero_div]
  have hnt : ¬ ∃ n : ℕ, s = -2 * ((n : ℂ) + 1) := by
    rintro ⟨n, hn⟩
    rw [hn] at hlo
    norm_num [Complex.mul_re, Complex.add_re] at hlo <;>
      linarith [Nat.cast_nonneg (α := ℝ) n]
  intro hP
  have heq : s.re = 1 / 2 := hP s hzeta hnt h1
  apply hi
  linarith only [hre, heq]

theorem pairDisk_nonreal_of_discriminant {u v : ℂ}
    (hd : (2 * (u ^ 2 + v ^ 2) - (u + v) ^ 2).re < 0) :
    u.im ≠ 0 ∨ v.im ≠ 0 := by
  have hid : 2 * (u ^ 2 + v ^ 2) - (u + v) ^ 2 = (u - v) * (u - v) := by ring
  by_contra! h
  rw [hid, Complex.mul_re, Complex.sub_re, Complex.sub_im, h.1, h.2] at hd
  nlinarith only [hd, sq_nonneg (u.re - v.re)]

theorem notP_of_pairDisk_moments {T : ℝ} {u v p₁ p₂ : ℂ}
    (hu : ‖u‖ < 1 / 2) (hv : ‖v‖ < 1 / 2)
    (hzu : pairDiskXi T u = 0) (hzv : pairDiskXi T v = 0)
    (h₁ : p₁ = u + v) (h₂ : p₂ = u ^ 2 + v ^ 2)
    (hd : (2 * p₂ - p₁ ^ 2).re < 0) : ¬ P := by
  rw [h₁, h₂] at hd
  rcases pairDisk_nonreal_of_discriminant hd with h | h
  · exact notP_of_pairDiskXi_zero hu h hzu
  · exact notP_of_pairDiskXi_zero hv h hzv
```
