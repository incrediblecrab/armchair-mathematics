REPORT:

Neither `answer_P` nor `answer_notP` was proved. The centered clipped density gives a rigorous **\(4/3\)** lower bound for the sign-triple tetrahedron, below the required **\(\sqrt2\)**. There is also an exact obstruction for translated mixtures: if every component has \(0\le t\le1\) and \(\sqrt2\,t<R\le1-t\), no choice of nonnegative weights can improve \(4/3\) while keeping every line integral at most one. Outside that regime, the numerical search found no improvement but does not prove impossibility.

**Centered baseline.** Write the vertices as \(v_i\), so \(T=\{x:v_i\cdot x\ge-1\text{ for all }i\}\), and put \(r=1/\sqrt3\). Take the density
\[
f_{c,R}(x)=\frac{1}{\pi\sqrt{R^2-\|x-c\|^2}}
\quad\text{for }\|x-c\|<R,
\]
and zero elsewhere. On a secant line at distance \(d<R\) from \(c\), put \(h=\sqrt{R^2-d^2}\) and measure the line coordinate \(s\) from its closest point to \(c\). The full chord integral is \(\pi^{-1}[\arcsin(s/h)]_{-h}^h=1\). Clipping to \(T\) only decreases it. By Fubini, the clipped mass in any cylinder is at most its base area, so the total clipped mass is a lower bound for every cover of \(T\).

The full ball mass is \(\pi R^2\), by integration over parallel lines. A face plane at distance \(d\in[0,R]\) cuts off mass
\[
C_R(d)=R^2\arccos(d/R)-d\sqrt{R^2-d^2}.
\]
Indeed, integrating along lines parallel to the face gives the area of a circular segment, \(\int_d^R2\sqrt{R^2-s^2}\,ds\). Set \(C_R(d)=0\) for \(d\ge R\). For the centered ball with \(R\le1\), the four exterior caps are disjoint: violating faces \(i,j\) strictly gives \(-(v_i+v_j)\cdot x>2\), whereas \(\|v_i+v_j\|=2\). Thus for \(r\le R\le1\) the retained mass is exactly
\[
M(0,R)=\pi R^2-4C_R(r).
\]
Its derivative for \(R>r\) is \(2R(\pi-4\arccos(r/R))\), positive before \(R=\sqrt2\,r\) and negative after. Substitution there gives \(4r^2=4/3\). For \(R<r\) the mass is just \(\pi R^2<4/3\).

For comparison, the tetrahedron’s projection area is \(\sum_i|v_i\cdot u|\): each face has area \(2\sqrt3\) and normal \(-v_i/\sqrt3\), and the front and back faces each project onto the shadow once up to null sets. The four numbers \(v_i\cdot u\) sum to zero and their squares sum to \(4\), since \(\sum_i v_i v_i^\top=4I\). If their positive sum is \(s\), their squared sum is at most \(s^2+s^2\), hence the projection area \(2s\) is at least \(2\sqrt2\). Equality holds at \(u=(1,1,0)/\sqrt2\).

**Translated mixtures.** For \(c=t v_0\), \(0\le t\le1\), the four face distances are \(d_0=(1+3t)r\) and \(d_1=d_2=d_3=(1-t)r\). For \(R\le1-t\) the caps are still disjoint: two strict violations imply
\[
(v_i+v_j)\cdot(c-x)>2+(v_i+v_j)\cdot c\ \ge\ 2(1-t),
\]
which is impossible for \(\|c-x\|\le1-t\). On \(d\ge0\), \(C_R(d)\) is convex because its derivative \(-2\sqrt{\max(R^2-d^2,0)}\) is nondecreasing. The four distances average to \(r\), so \(\sum_i C_R(d_i)\ge4C_R(r)\). Thus \(M(t,R)\le M(0,R)\le4/3\) throughout this disjoint-cap regime.

The mass comparison alone would not exclude rescaling a mixture. But if also \(R>\sqrt2\,t\), the \(x\)-axis meets each of the four translated balls in a secant, since its distance to each center is \(\sqrt2\,t\). Each entire secant is in \(T\): its points satisfy \(|x|\le t+R\le1\), and \(T\) contains the axis segment \([-1,1]\). Consequently the **same line** has load one for every such component. Line domination forces their weights to sum to at most one, proving the mixture obstruction stated above.

**What failed.** The sampled linear program started with 474 candidate symmetric atoms and 6,108 chord constraints. Loads used the difference of the two arcsines at the actual clipped endpoints. The only selected atom was \(t=0,\ R=\sqrt{2/3}\), with weight one and quadrature objective \(1.33332937105\). The finer chord grids tested that selected atom, not a continuum of translated parameters. This is not a certificate for the unrestricted mixture problem.

The attempted upper certificate using only segments from one edge midpoint to points on the opposite edge is **provably insufficient**, not just poorly sampled. Take the equal mixture at \(t=1/3,\ R=2/(3\sqrt3)\). All four balls are inscribed since \(R=(1-t)r\), so its mass is \(4\pi/27\). By symmetry a proposed segment runs from \((-1,0,0)\) to \((1,a,a)\). Two centers have distance \(\sqrt2\,t>R\) from the plane \(y=z\). Of the other two centers, at least one has both transverse coordinates opposite in sign to \(a\), so is also at distance at least \(\sqrt2\,t\) from the segment. Hence the segment load is at most \(1/4\). Any nonnegative weighting of these segments with total weight \(4/3\) can account for at most \(1/3<4\pi/27\) on this atom. A certificate ruling out improvement in the remaining parameter regimes would need other chords.

**Lean result.** The following compiled in turn 5 without `sorry`. It proves the scalar cap-expression bound, its exact peak value, and a translated positive-part inequality. It does not formalize the geometric mass identity or prove either requested answer theorem.

```lean
private theorem cap_angle_bound (x : ℝ) (hx0 : 0 ≤ x) (hxp : x ≤ Real.pi) :
    Real.pi / 4 - x + Real.sin x * Real.cos x - Real.cos x ^ 2 ≤ 0 := by
  let f : ℝ → ℝ := fun y => Real.pi / 4 - y + Real.sin y * Real.cos y - Real.cos y ^ 2
  have df (y : ℝ) : HasDerivAt f (2 * Real.sin y * (Real.cos y - Real.sin y)) y := by
    have dc := Real.hasDerivAt_cos y
    have ds := Real.hasDerivAt_sin y
    have d := ((((hasDerivAt_const y (Real.pi / 4)).sub (hasDerivAt_id y)).add
      (ds.mul dc)).sub (dc.mul dc))
    simp only [f, pow_two]
    convert d using 1 <;> first
      | rfl
      | (try norm_num [id, smul_eq_mul]) <;> nlinarith only [Real.sin_sq_add_cos_sq y]
  have cont : Continuous f := by dsimp [f]; fun_prop
  have hfac (y : ℝ) :
      Real.sin (Real.pi / 4 - y) = (Real.sqrt 2 / 2) * (Real.cos y - Real.sin y) := by
    rw [Real.sin_sub, Real.sin_pi_div_four, Real.cos_pi_div_four]
    ring
  have hp : 0 < Real.sqrt 2 / 2 := by positivity
  have p := Real.pi_pos
  have left : MonotoneOn f (Icc 0 (Real.pi / 4)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) cont.continuousOn
      (fun y _ => (df y).differentiableAt.differentiableWithinAt)
    intro y hy
    have h : y ∈ Icc 0 (Real.pi / 4) := interior_subset hy
    rw [(df y).deriv]
    have hs := Real.sin_nonneg_of_nonneg_of_le_pi (show 0 ≤ Real.pi / 4 - y by linarith [h.2])
      (show Real.pi / 4 - y ≤ Real.pi by linarith [h.1])
    rw [hfac] at hs
    have hd : 0 ≤ Real.cos y - Real.sin y := by
      by_contra! hn
      exact (not_lt_of_ge hs) (mul_neg_of_pos_of_neg hp hn)
    exact mul_nonneg (mul_nonneg (by norm_num)
      (Real.sin_nonneg_of_nonneg_of_le_pi h.1 (by linarith [h.2]))) hd
  have right : AntitoneOn f (Icc (Real.pi / 4) Real.pi) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) cont.continuousOn
      (fun y _ => (df y).differentiableAt.differentiableWithinAt)
    intro y hy
    have h : y ∈ Icc (Real.pi / 4) Real.pi := interior_subset hy
    rw [(df y).deriv]
    have hs := Real.sin_nonneg_of_nonneg_of_le_pi (show 0 ≤ y - Real.pi / 4 by linarith [h.1])
      (show y - Real.pi / 4 ≤ Real.pi by linarith [h.2])
    have hn : Real.sin (Real.pi / 4 - y) ≤ 0 := by
      rw [show Real.pi / 4 - y = -(y - Real.pi / 4) by ring, Real.sin_neg]
      linarith
    rw [hfac] at hn
    have hd : Real.cos y - Real.sin y ≤ 0 := by
      by_contra! hpos
      exact (not_lt_of_ge hn) (mul_pos hp hpos)
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by norm_num)
      (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [h.1]) h.2)) hd
  have peak : f (Real.pi / 4) = 0 := by
    simp [f, Real.sin_pi_div_four, Real.cos_pi_div_four, pow_two]
  change f x ≤ 0
  rw [← peak]
  by_cases h : x ≤ Real.pi / 4
  · exact left ⟨hx0, h⟩ ⟨by linarith, le_rfl⟩ h
  · exact right ⟨le_rfl, by linarith⟩ ⟨le_of_not_ge h, hxp⟩ (le_of_not_ge h)

theorem centered_cap_mass_le (r R : ℝ) (hr : 0 < r) (hR : r ≤ R) :
    Real.pi * R ^ 2 - 4 * (R ^ 2 * Real.arccos (r / R) -
      r * Real.sqrt (R ^ 2 - r ^ 2)) ≤ 4 * r ^ 2 := by
  let x := Real.arccos (r / R)
  have hp : 0 < R := lt_of_lt_of_le hr hR
  have hc : Real.cos x = r / R :=
    Real.cos_arccos (by linarith [div_pos hr hp]) ((div_le_one hp).mpr hR)
  have hcR : Real.cos x * R = r := (eq_div_iff hp.ne').mp hc
  have hx0 : 0 ≤ x := Real.arccos_nonneg _
  have hxp : x ≤ Real.pi := Real.arccos_le_pi _
  have hs := Real.sin_nonneg_of_nonneg_of_le_pi hx0 hxp
  have hsq : (Real.sin x * R) ^ 2 = R ^ 2 - r ^ 2 := by
    rw [← hcR]
    linear_combination R ^ 2 * Real.sin_sq_add_cos_sq x
  have hsR : Real.sqrt (R ^ 2 - r ^ 2) = Real.sin x * R := by
    rw [← hsq, Real.sqrt_sq (mul_nonneg hs hp.le)]
  change Real.pi * R ^ 2 - 4 * (R ^ 2 * x - r * Real.sqrt (R ^ 2 - r ^ 2)) ≤ 4 * r ^ 2
  rw [hsR, ← hcR]
  nlinarith only [mul_nonpos_of_nonpos_of_nonneg (cap_angle_bound x hx0 hxp) (sq_nonneg R)]

theorem centered_cap_mass_at_peak (r : ℝ) (hr : 0 < r) :
    let R := Real.sqrt 2 * r
    Real.pi * R ^ 2 - 4 * (R ^ 2 * Real.arccos (r / R) -
      r * Real.sqrt (R ^ 2 - r ^ 2)) = 4 * r ^ 2 := by
  dsimp only
  have ht := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hp : 0 < Real.sqrt 2 * r := by positivity
  have hratio : r / (Real.sqrt 2 * r) = Real.sqrt 2 / 2 := by
    apply (div_eq_iff hp.ne').mpr
    linear_combination -r / 2 * ht
  have hangle : Real.arccos (Real.sqrt 2 / 2) = Real.pi / 4 := by
    rw [← Real.cos_pi_div_four]
    exact Real.arccos_cos (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hrad : (Real.sqrt 2 * r) ^ 2 - r ^ 2 = r ^ 2 := by
    rw [mul_pow, ht]
    ring
  rw [hratio, hangle, hrad, Real.sqrt_sq hr.le]
  ring

theorem translated_cap_slice_lower (q r t : ℝ) :
    4 * max (q - r) 0 ≤ max (q - (1 + 3 * t) * r) 0 +
      3 * max (q - (1 - t) * r) 0 := by
  by_cases h : 0 ≤ q - r
  · rw [max_eq_left h]
    nlinarith only [le_max_left (q - (1 + 3 * t) * r) 0,
      le_max_left (q - (1 - t) * r) 0]
  · rw [max_eq_right (le_of_not_ge h)]
    linarith only [le_max_right (q - (1 + 3 * t) * r) 0,
      le_max_right (q - (1 - t) * r) 0]
```
