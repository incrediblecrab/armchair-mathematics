```lean
theorem galerkin_shell_radii {r s M K N : ℝ}
    (hdiff : |s-r| ≤ M) (hband : M ≤ K) (hcut : 2*K ≤ N) (hs : N ≤ s) :
    M ≤ min r s := by
  apply le_min <;> linarith only [hdiff, hband, hcut, hs, le_abs_self (s-r), abs_nonneg (s-r)]

theorem galerkin_signed_pair {r s M W T F B : ℝ}
    (hr : 0 < r) (hs : 0 < s) (hW : 0 ≤ W)
    (hdiff : |s-r| ≤ M) (hclose : M ≤ min r s)
    (ht : |T| ≤ min r s * W) (hf : |F| ≤ M*W) (hb : |B| ≤ M*W) :
    |(s*(T+F) + r*(-T+B)) / (2*Real.sqrt (r*s))| ≤ 2*M*W := by
  let l := min r s
  have hM : 0 ≤ M := (abs_nonneg _).trans hdiff
  have hl : 0 ≤ l := le_min hr.le hs.le
  have hlr : l ≤ r := min_le_left _ _
  have hls : l ≤ s := min_le_right _ _
  have hgm : l ≤ Real.sqrt (r*s) :=
    Real.le_sqrt_of_sq_le (by simpa only [pow_two] using mul_le_mul hlr hls hl hr.le)
  have hsum : s+r ≤ 3*l := by
    rcases le_total r s with h | h
    · have he : l = r := min_eq_left h
      linarith only [hdiff, hclose.trans hlr, le_abs_self (s-r), he]
    · have he : l = s := min_eq_right h
      linarith only [hdiff, hclose.trans hls, neg_le_abs (s-r), he]
  have hpos : 0 < 2*Real.sqrt (r*s) := by positivity
  rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
  calc
    |s*(T+F) + r*(-T+B)| = |(s-r)*T + s*F + r*B| := by
      rw [show s*(T+F) + r*(-T+B) = (s-r)*T + s*F + r*B by ring]
    _ ≤ |(s-r)*T + s*F| + |r*B| := abs_add_le _ _
    _ ≤ (|(s-r)*T| + |s*F|) + |r*B| := add_le_add_right (abs_add_le _ _) _
    _ = |s-r|*|T| + s*|F| + r*|B| := by simp only [abs_mul, abs_of_pos hs, abs_of_pos hr]
    _ ≤ M*(l*W) + s*(M*W) + r*(M*W) :=
      add_le_add (add_le_add (mul_le_mul hdiff ht (abs_nonneg _) hM)
        (mul_le_mul_of_nonneg_left hf hs.le)) (mul_le_mul_of_nonneg_left hb hr.le)
    _ ≤ _ := by
      nlinarith only [mul_le_mul_of_nonneg_right hsum (mul_nonneg hM hW),
        mul_le_mul_of_nonneg_right hgm (mul_nonneg hM hW)]

theorem galerkin_rate_le_iff (a b d D : ℝ) :
    (a+d+Real.sqrt ((a-d)^2+4*b^2))/2 ≤ D ↔
      a ≤ D ∧ d ≤ D ∧ b^2 ≤ (D-a)*(D-d) := by
  let r := Real.sqrt ((a-d)^2+4*b^2)
  change (a+d+r)/2 ≤ D ↔ _
  have hr : r^2 = (a-d)^2+4*b^2 := Real.sq_sqrt (by positivity)
  have hn : 0 ≤ r := Real.sqrt_nonneg _
  have ha : |a-d| ≤ r := Real.le_sqrt_of_sq_le (by rw [sq_abs]; nlinarith only [sq_nonneg b])
  constructor
  · intro h
    have hu : r ≤ 2*D-a-d := by linarith only [h]
    refine ⟨by linarith only [hu, ha, le_abs_self (a-d)],
      by linarith only [hu, ha, neg_le_abs (a-d)], ?_⟩
    nlinarith only [hr, mul_self_le_mul_self hn hu]
  · rintro ⟨h₁,h₂,h₃⟩
    by_contra! h
    have hp : 0 < r-(2*D-a-d) := by linarith only [h]
    have hq : 0 < r+(2*D-a-d) := by linarith only [hp,h₁,h₂]
    nlinarith only [hr, h₃, mul_pos hp hq]
```
