REPORT:

Neither `answer_P` nor `answer_notP` is proved. The tilt test does give a restriction on a sharp dual measure for the unit-edge regular tetrahedron: **no volume density in \(L^5\), in particular no bounded density, can certify the sharp mass \(h=1/(4\sqrt2)\).** The symmetric-difference test, polynomial rejection test, and scalar seam estimates compiled in Lean. The geometric deduction of the \(L^5\) obstruction below is informal.

**The test on all six edges.** By a sharp dual measure I mean a positive measure \(\mu\) supported on the tetrahedron, of mass \(h\), whose orthogonal projection in every direction is dominated by planar area. For any choice of edge, let \(a,b\) be the two barycentric coordinates omitted by its endpoints and put
\[
s=a+b,\qquad d=(a-b)/2,\qquad x=(\lambda_k-\lambda_l)/2
\]
for the remaining two coordinates. Then \((x,d,s/\sqrt2)\) are orthonormal coordinates up to translation: their values at the four vertices have all six pairwise distances equal to one. Write \(y=(d,s/\sqrt2)\).

The portion \(s<1/2\) projects along \(x\) to \(T=\{0<s<1/2,\ |d|<s/2\}\), up to null boundaries. Its area is \(\int_0^{1/2}s\,ds/\sqrt2=h/2\). The portion \(s>1/2\) has the same projection area along \(d\). The seam carries no mass since it projects along \(x\) to a line. Thus both area bounds must be equalities, and the \(y\)-marginal on \(T\) is exactly \(dy\). This argument applies to each of the six choices of edge.

Let \(M(y)=\mathbb E_\mu[x^2\mid y]\) there. For a planar unit vector \(v\) and a nonnegative \(C^2\) test \(\phi\) supported on \(\overline T\), set \(F(t)=\int\phi(y-txv)\,d\mu\) and \(J=\int\phi\,dy\). The shear map is orthogonal projection along \((1,tv)\) followed by a planar map with area factor \(\sqrt{1+t^2}\). Consequently \(F(t)\le J/\sqrt{1+t^2}\), with equality at zero. Taking the symmetric second difference gives
\[
\int_T M\,\partial_v^2\phi\,dy\le -J. \tag{1}
\]
Indeed the pointwise symmetric quotient converges to \(x^2\partial_v^2\phi\) and is bounded in absolute value by \(x^2\|\partial_v^2\phi\|_\infty\). No differentiability of \(M\) or density of \(\mu\) is needed.

For the specified test \(\phi=((s+2d)(s-2d)(1-2s))^3\) on \(T\), zero elsewhere, the extension is \(C^2\) and **\(J/h=1/184800\)**. In the unit \(d\)-direction, \(\int_{-s/2}^{s/2}\partial_d^2\phi\,dd=0\) for every \(s\). Hence **any \(M\) depending only on \(s\) fails** (1). In particular the candidate \(1_K+1_O\) has \(M=((1-s)^3+s^3)/12\): the two centered chord intervals have lengths \(1-s\) and \(s\), with total density integral one. Its Hessian in the orthonormal offset coordinates has eigenvalues \(0,1\). Integrating by parts, its two excesses over the allowed right side of (1), divided by \(h\), are exactly \(1/184800\) and \(1/92400\).

**Why even an \(L^5\) density is impossible.** Put
\[
G(s,d)=3s/16-s^2/4-d^2/2,\qquad H=M-G .
\]
The Hessian of \(G\) in \(y\) is \(-I\). Thus (1) on interior tests says every directional second derivative of \(H\) is distributionally nonpositive. This gives a concave representative: interior mollifications are concave and uniformly bounded, hence locally equicontinuous, and converge distributionally to \(H\). Also \(H\ge0\): \(G\) vanishes at the three vertices, \(M\ge0\), and concavity interpolates the resulting nonnegative lower limits at the vertices.

At almost every \(s<1/2\), \(d\) is conditionally uniform on \([-s/2,s/2]\). Projection along the opposite edge bounds the conditional density of \(x\) by \(1/s\): the joint \((s,x)\)-marginal is bounded by \(ds\,dx/\sqrt2\), whereas the \(s\)-marginal is \(s\,ds/\sqrt2\). The support interval for \(x\) has length \(1-s\) and is centered at zero. Its largest possible second moment is obtained by filling the two outer ends at density \(1/s\), leaving the centered interval of length \(1-2s\) empty. This maximizes the integral because any mass moved from the ends to the empty interval moves to smaller \(x^2\). Subtracting the slice mean of \(G\) gives
\[
\frac1s\int_{-s/2}^{s/2} H(s,d)\,dd
 \le \frac{(1-s)^3-(1-2s)^3}{12s}
       -\left(\frac{3s}{16}-\frac{7s^2}{24}\right)
 =\frac{(1-2s)(4-7s)}{16}.
\]
The mean bound extends to every interior \(s\) by boundedness and interior continuity, using \(d=s\eta\) in the integral.

Fix \((s,d)\in T\), \(0<e<1\), and \(t=es+(1-e)/2\). Interpolating this point with the whole seam segment using weights \(e,1-e\) gives an interval of width \((1-e)/2\) at height \(t\) where \(H\ge eH(s,d)\). This follows by approaching the seam from inside, using \(H\ge0\) and interior continuity. The slice bound therefore gives
\[
eH(s,d)(1-e)/2\le t(1-2t)(4-7t)/16.
\]
Divide by \(e\), use \(1-2t=e(1-2s)\), and let \(e\downarrow0\). The result is \(H(s,d)\le(1-2s)/32\). At the corner \(d=s/2-b\), set \(\delta=1/2-s\). The resulting bound is
\[
M(s,d)\le G(s,d)+(1-2s)/32\le(\delta+b)/4.
\]
For the last inequality the difference between the right side and the middle expression is \(3\delta^2/8+\delta b/2+b^2/2\).

Now suppose \(d\mu=\rho\,dx\,dy\). Saturation gives \(\int\rho(x,y)\,dx=1\) for almost every \(y\in T\). With \(\epsilon=\delta+b\), the second-moment bound forces at least half this mass into \(|x|\le\sqrt{\epsilon/2}\). Hölder on that interval of length \(\sqrt{2\epsilon}\) gives
\[
\int \rho(x,y)^5\,dx\ \ge\ \frac{(1/2)^5}{(\sqrt{2\epsilon})^4}
=\frac1{128\epsilon^2}.
\]
But \(dy=d\delta\,db/\sqrt2\), and the corner region \(\delta,b>0,\ \delta+b<1/8\) lies inside \(T\). Integrating the lower bound there gives a positive constant times \(\int_0^{1/8}d\epsilon/\epsilon=\infty\).

This rules out a bounded or \(L^5\) **exact** certificate, not a sequence approaching the sharp mass. The numerical moment tests found no incompatibility for unrestricted measures: the three atomic LP optima were approximately \(-9.9102,-5.7810,-3.4653\), all below the rejection threshold \(-1\); the larger outer relaxations returned no infeasibility certificate. The tilt line remains useful for testing singular candidates, but even excluding every sharp dual measure would not itself exhibit a cylinder cover violating `P`.

**Compiled Lean text.** The following are the symmetric-difference and polynomial results from turn 7 and the scalar seam results from turn 3. They do not assume or assert the unformalized geometric bridge.

```lean
open Filter Topology

theorem edgeTilt_second_test (F : ℝ → ℝ) (J D : ℝ)
    (sat : F 0 = J)
    (cap : ∀ t : ℝ, F t ≤ J / Real.sqrt (1+t^2))
    (t : ℕ → ℝ) (ht : ∀ n, 0 < t n) (ht0 : Tendsto t atTop (𝓝 0))
    (hD : Tendsto (fun n => (F (t n) + F (-t n) - 2*F 0)/(t n)^2)
      atTop (𝓝 D)) : D ≤ -J := by
  let c (u : ℝ) := Real.sqrt (1+u^2)
  have hc (u : ℝ) : 0 < c u := by dsimp [c]; positivity
  have hc2 (u : ℝ) : (c u)^2 = 1+u^2 := Real.sq_sqrt (by positivity)
  have est (u : ℝ) (hu : 0 < u) :
      (F u + F (-u) - 2*F 0)/u^2 ≤ -2*J/(c u*(1+c u)) := by
    have hm : F (-u) ≤ J / c u := by simpa [c] using cap (-u)
    have hden : 0 < 1+c u := add_pos zero_lt_one (hc u)
    have hrat : 1-c u = -u^2/(1+c u) := by
      apply (eq_div_iff (ne_of_gt hden)).2
      nlinarith [hc2 u]
    calc
      _ ≤ (J/c u + J/c u - 2*J)/u^2 := by
        rw [sat]
        exact div_le_div_of_nonneg_right
          (sub_le_sub_right (add_le_add (cap u) hm) _) (sq_nonneg u)
      _ = (2*J*(1-c u))/(c u*u^2) := by
        field_simp [ne_of_gt (hc u), ne_of_gt hu] <;> ring
      _ = _ := by
        rw [hrat]
        field_simp [ne_of_gt (hc u), ne_of_gt hden, ne_of_gt hu]
  have hd : Continuous (fun u : ℝ => c u*(1+c u)) := by dsimp [c]; fun_prop
  have hn (u : ℝ) : c u*(1+c u) ≠ 0 :=
    (mul_pos (hc u) (add_pos zero_lt_one (hc u))).ne'
  have hcont : Continuous (fun u : ℝ => -2*J/(c u*(1+c u))) :=
    continuous_const.div hd hn
  have hle := le_of_tendsto_of_tendsto' hD ((hcont.tendsto 0).comp ht0)
    (fun n => est (t n) (ht n))
  change D ≤ -2*J/(c 0*(1+c 0)) at hle
  norm_num [c] at hle
  linarith

theorem edgeTilt_integrated_test {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (f : ℝ → α → ℝ) (J : ℝ) (t : ℕ → ℝ)
    (ht : ∀ n, 0 < t n) (ht0 : Tendsto t atTop (𝓝 0))
    (hf : ∀ u, Integrable (f u) μ)
    (sat : ∫ z, f 0 z ∂μ = J)
    (cap : ∀ u, ∫ z, f u z ∂μ ≤ J / Real.sqrt (1+u^2))
    (g bound : α → ℝ) (hb : Integrable bound μ)
    (hbound : ∀ n, ∀ᵐ z ∂μ,
      ‖(f (t n) z + f (-t n) z - 2*f 0 z)/(t n)^2‖ ≤ bound z)
    (hlim : ∀ᵐ z ∂μ, Tendsto
      (fun n => (f (t n) z + f (-t n) z - 2*f 0 z)/(t n)^2) atTop (𝓝 (g z))) :
    ∫ z, g z ∂μ ≤ -J := by
  let Q (n : ℕ) (z : α) := (f (t n) z + f (-t n) z - 2*f 0 z)/(t n)^2
  have hi (n : ℕ) : Integrable (Q n) μ :=
    (((hf (t n)).add (hf (-t n))).sub ((hf 0).const_mul 2)).div_const _
  have hh : Tendsto (fun n => ∫ z, Q n z ∂μ) atTop (𝓝 (∫ z, g z ∂μ)) :=
    tendsto_integral_of_dominated_convergence bound (fun n => (hi n).aestronglyMeasurable)
      hb hbound hlim
  apply edgeTilt_second_test (fun u => ∫ z, f u z ∂μ) J _ sat cap t ht ht0
  have he (n : ℕ) : (∫ z, Q n z ∂μ) =
      ((∫ z, f (t n) z ∂μ) + (∫ z, f (-t n) z ∂μ) - 2*(∫ z, f 0 z ∂μ))/(t n)^2 := by
    have ha : Integrable (fun z => f (t n) z + f (-t n) z) μ :=
      (hf (t n)).add (hf (-t n))
    have hb' : Integrable (fun z => 2*f 0 z) μ := (hf 0).const_mul 2
    have h₁ : (∫ z, f (t n) z + f (-t n) z - 2*f 0 z ∂μ) =
        (∫ z, f (t n) z + f (-t n) z ∂μ) - (∫ z, 2*f 0 z ∂μ) :=
      integral_sub ha hb'
    have h₂ : (∫ z, f (t n) z + f (-t n) z ∂μ) =
        (∫ z, f (t n) z ∂μ) + (∫ z, f (-t n) z ∂μ) := integral_add (hf _) (hf _)
    have h₃ : (∫ z, 2*f 0 z ∂μ) = 2*(∫ z, f 0 z ∂μ) := integral_const_mul _ _
    simp only [Q, integral_div, h₁, h₂, h₃]
  simpa only [he] using hh

private theorem edgeTilt_int4 (a b A B C D : ℝ) (i j k l : ℕ) :
    (∫ x in a..b, A*x^i+B*x^j+C*x^k+D*x^l) =
      A*((b^(i+1)-a^(i+1))/((i:ℝ)+1)) + B*((b^(j+1)-a^(j+1))/((j:ℝ)+1)) +
      C*((b^(k+1)-a^(k+1))/((k:ℝ)+1)) + D*((b^(l+1)-a^(l+1))/((l:ℝ)+1)) := by
  simp (disch := (apply Continuous.intervalIntegrable; fun_prop)) only
    [intervalIntegral.integral_add, intervalIntegral.integral_const_mul, integral_pow,
     Nat.cast_add, Nat.cast_one]

theorem edgeTilt_triangle_integral :
    4*(∫ s in (0:ℝ)..1/2, ∫ d in -(s/2)..s/2,
      ((s+2*d)*(s-2*d)*(1-2*s))^3) = 1/184800 := by
  have subint (s : ℝ) : (∫ d in -(s/2)..s/2, ((s+2*d)*(s-2*d)*(1-2*s))^3) =
      (16/35)*s^7*(1-2*s)^3 := by
    calc
      _ = ∫ d in -(s/2)..s/2, ((1-2*s)^3*s^6)*d^0 +
          (-12*(1-2*s)^3*s^4)*d^2 + (48*(1-2*s)^3*s^2)*d^4 +
          (-64*(1-2*s)^3)*d^6 := by
            apply intervalIntegral.integral_congr
            intro d hd
            ring
      _ = _ := by rw [edgeTilt_int4]; norm_num <;> ring
  have expn (s : ℝ) : (16/35)*s^7*(1-2*s)^3 =
      (16/35)*s^7 + (-96/35)*s^8 + (192/35)*s^9 + (-128/35)*s^10 := by ring
  simp only [subint, expn, edgeTilt_int4]
  norm_num

theorem edgeTilt_slice_second_zero (s : ℝ) :
    (∫ d in -(s/2)..s/2, (1-2*s)^3*(-24*s^4+576*s^2*d^2-1920*d^4)) = 0 := by
  calc
    _ = ∫ d in -(s/2)..s/2, (-24*(1-2*s)^3*s^4)*d^0 +
        (576*(1-2*s)^3*s^2)*d^2 + (-1920*(1-2*s)^3)*d^4 + 0*d^0 := by
          apply intervalIntegral.integral_congr
          intro d hd
          ring
    _ = _ := by rw [edgeTilt_int4]; norm_num <;> ring

theorem edgeTilt_reject_slice_only (M : ℝ → ℝ) :
    ¬ ((∫ s in (0:ℝ)..1/2, ∫ d in -(s/2)..s/2,
          M s*((1-2*s)^3*(-24*s^4+576*s^2*d^2-1920*d^4))) ≤
       -(∫ s in (0:ℝ)..1/2, ∫ d in -(s/2)..s/2, ((s+2*d)*(s-2*d)*(1-2*s))^3)) := by
  have hz (s : ℝ) : (∫ d in -(s/2)..s/2,
      M s*((1-2*s)^3*(-24*s^4+576*s^2*d^2-1920*d^4))) = 0 := by
    rw [intervalIntegral.integral_const_mul, edgeTilt_slice_second_zero, mul_zero]
  intro h
  simp only [hz, intervalIntegral.integral_zero] at h
  linarith only [h, edgeTilt_triangle_integral]

theorem edgeTilt_slice_slack (s : ℝ) (hs : 0 < s) :
    ((1-s)^3 - (1-2*s)^3)/(12*s) - (3*s/16 - 7*s^2/24) =
      (1-2*s)*(4-7*s)/16 := by
  field_simp
  ring

theorem edgeTilt_seam_barrier (s H : ℝ) (hs : 0 ≤ s) (hs' : s < 1/2)
    (h : ∀ e : ℝ, 0 < e → e < 1 →
      let t := e*s + (1-e)/2
      e*H*(1-e)/2 ≤ t*((1-2*t)*(4-7*t)/16)) :
    H ≤ (1-2*s)/32 := by
  let F : ℝ → ℝ := fun e =>
    let t := e*s + (1-e)/2
    t*((1-2*s)*(4-7*t)/16) - H*(1-e)/2
  have hp (e : ℝ) (he : 0 < e) (he' : e < 1) : 0 ≤ F e := by
    have hh := h e he he'
    dsimp only at hh
    apply nonneg_of_mul_nonneg_right (a := e) _ he
    dsimp only [F]
    linarith only [show e * (((e*s+(1-e)/2)*((1-2*s)*(4-7*(e*s+(1-e)/2))/16)) -
      H*(1-e)/2) =
      (e*s+(1-e)/2)*((1-2*(e*s+(1-e)/2))*(4-7*(e*s+(1-e)/2))/16) -
      e*H*(1-e)/2 by ring, hh]
  have hc : Continuous F := by dsimp [F]; fun_prop
  have hclosed : IsClosed {e | 0 ≤ F e} := isClosed_le continuous_const hc
  have hsub : Ioo (0:ℝ) 1 ⊆ {e | 0 ≤ F e} := fun e he => hp e he.1 he.2
  have hzero : (0:ℝ) ∈ closure (Ioo (0:ℝ) 1) := by
    rw [closure_Ioo (by norm_num : (0:ℝ) ≠ 1)]
    exact ⟨le_rfl, by norm_num⟩
  have hf : 0 ≤ F 0 := (closure_minimal hsub hclosed) hzero
  dsimp only [F] at hf
  linarith

theorem edgeTilt_corner_variance (s b M : ℝ) (hs : 0 ≤ s) (hs' : s ≤ 1/2)
    (hb : 0 ≤ b)
    (h : M ≤ 3*s/16 - s^2/4 - (s/2-b)^2/2 + (1-2*s)/32) :
    M ≤ (1/2-s)/4 + b/4 := by
  nlinarith only [h, sq_nonneg (s-1/2), sq_nonneg b,
    mul_nonneg (sub_nonneg.mpr hs') hb]
```
