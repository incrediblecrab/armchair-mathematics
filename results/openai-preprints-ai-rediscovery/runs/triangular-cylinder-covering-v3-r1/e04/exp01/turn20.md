REPORT:

**Neither `answer_P` nor `answer_notP` is proved.** The six saturated edge triangles of the regular tetrahedron are incompatible with a sharp dominated-projection measure. The contradiction does **not** require the middle-slice disk limits: the short-coordinate marginals already force a moment of the wrong sign.

There is also a quantitative obstruction. For the sign-product-\(+1\) tetrahedron \(T\), I obtain a pointwise **fractional** cylinder cover of cost at most
\[
\left(1-\frac1{600000000}\right)\sqrt2,
\qquad \sqrt2=\tfrac12 A_{\min}(T).
\]
Consequently, a measure dominated by planar area in the directions used by this cover cannot certify the requested bound, even approximately up to that gap. The geometric assembly below is an argument on paper; the finite-tilt Jacobian, polynomial identities, chord inequality, integrals, and final budget inequality were separately checked in Lean.

### The joint moment contradiction

Write a point of \(T\) as \((a,b,c)\). On the half with \(\eta a\ge0\), \(\eta\in\{-1,1\}\), put
\[
s=\eta a,\qquad x=(b-\eta c)/2,\qquad y=(b+\eta c)/2.
\]
At height \(s\), the tetrahedron inequalities are \(|x|\le(1-s)/2\) and \(|y|\le(1+s)/2\). The orthonormal base coordinates of the long-edge projection are \(B=(s,\sqrt2 x)\), and its physical fiber height is \(h=\sqrt2 y\). Put
\[
u=(1-s)/2+x,\qquad v=(1-s)/2-x.
\]
Thus \(s,u,v\ge0\) and \(s+u+v=1\). Each half projects onto a triangle of physical area \(\sqrt2/2\). The two halves cover \(T\); the same description holds for each cyclic choice of first coordinate.

Suppose a measure supported on \(T\) has mass \(\sqrt2\) and all its axis projections are dominated by area. The plane \(a=0\) has zero measure, since its image under the long-edge projection lies in a line. Each half has mass at most its triangle area, so both attain equality. Domination and equality of total masses imply that each half projects to *exactly* planar area on its triangle. After normalizing the mass to one and folding the two charts together, the base law is therefore
\[
d\tau=2\,ds\,dx,\qquad 0\le s\le1,\quad |x|\le(1-s)/2.
\]

Here is the finite-tilt implication. For an orthonormal frame \(e,d,w\), with \(e\) the fiber axis and \(d\) a base direction, set \(q=\sqrt{1+\delta^2}\). The axis \((e+\delta d)/q\) has perpendicular orthonormal frame \((d-\delta e)/q,w\). Consequently the oblique coordinates \(B-\delta h d\) are the orthogonal projection coordinates stretched by \(q\) in one direction. Their pushforward is dominated by \(q^{-1}\,dB\), **not** \(q\,dB\).

For a nonnegative smooth \(\phi\) compactly supported inside a saturated triangle, apply this bound at both signs of \(\delta\), subtract \(2\int\phi\,dB\) using saturation, and divide by \(\delta^2\). Since \(h\) is bounded, Taylor's formula and dominated convergence give
\[
\int M_2\,\partial_d^2\phi\,dB\ \le\ -\int\phi\,dB,
\qquad M_2\,dB=(B)_*(h^2\,d\mu).
\]
This holds for every unit \(d\), so \(M_2+\|B\|^2/2\) has a concave representative on the open triangle: mollifying on interior subtriangles gives nonpositive Hessian, and passage to the limit gives concavity. Since \(h^2=2y^2\), the required curvature parameter in the following test is \(\gamma=1\):
\[
m(s,x)+\gamma(s^2+2x^2)/4\quad\text{concave},\qquad
m(s,x)=\mathbb E[y^2\mid s,x].
\]
The six conditional moments can be averaged in common folded coordinates because their base laws agree.

Now define
\[
L=s^2+8x^2-\tfrac12,\qquad V=(s^2-\tfrac12)(s^2-x^2).
\]
The key identity is pointwise:
\[
\sum_{\rm cyc}\bigl(Ly^2-V\bigr)=0.
\]
Indeed, each summand equals
\[
(a^2-\tfrac12)\bigl((b^2+c^2)/2-a^2\bigr)+(b^2-c^2)^2/2,
\]
independently of the half chosen, and cyclic summation cancels every monomial. Therefore the cyclic mean \(H\) of \(\mathbb E[Ly^2]\) is determined entirely by the visible marginals:
\[
H=\int V\,d\tau=\frac1{720}>0.
\]

On the other hand, \(\int Lg\,d\tau\le0\) for any bounded concave \(g\) on the triangle. To see the sign, write \(k(p,q)=p^2+q^2-4pq\). Then
\[
L=\frac{k(s,u)+k(s,v)+5k(u,v)}4.
\]
For each pair \(p,q\), hold the unused coordinate fixed, and parametrize the chord by \(p=\ell t,\ q=\ell(1-t)\). The kernel is \(\ell^2(6t^2-6t+1)\), and the conditional base law is uniform in \(t\). Subtract from \(g\) the affine secant through the two roots \((3\pm\sqrt3)/6\). Concavity puts \(g\) above that secant between the roots and below it outside. The kernel has the opposite signs, and integrates to zero against every affine function. This proves the chord inequality, hence the triangle inequality by integration.

Applying it to the curvature-corrected moment gives the exact necessary condition
\[
0\ \ge\ H+\gamma\int L(s^2+2x^2)/4\,d\tau
=\frac1{720}+\gamma\frac{13}{1440}.
\]
Thus **\(\gamma\le-2/13\)**. Even ordinary concavity (\(\gamma=0\)) is impossible, whereas tilt domination requires \(\gamma=1\).

### Finite, pointwise version and its cost

The contradiction can be made quantitative without taking derivatives or assuming saturation. Set \(\varepsilon=1/4032\). For each pair \(p,q\) among \(s,u,v\), use the chart test \(f=p^2q^2\) on the triangle and zero outside. Tilt it by replacing \((p,q)\) with \((p\pm\varepsilon y,q\mp\varepsilon y)\), keeping the unused coordinate fixed. On an active chart that unused coordinate is nonnegative, so the shifted value is just the product of the squares of the positive parts. Write \(\bar f\) for the average of the two shifted values. Then
\[
\bar f-f\ \ge\
\varepsilon^2\left(k(p,q)y^2-4\,\mathbf1_{\min(p,q)\le\varepsilon}\right).
\]
Indeed the **unclipped** average difference is exactly \((\varepsilon y)^2k(p,q)+(\varepsilon y)^4\). Clipping loses nothing outside the indicated strip. Inside it, if a shifted coordinate becomes negative, its absolute value is at most \(\varepsilon\) and the other coordinate has absolute value at most \(2\), proving the loss bound.

Use weights \(1/4,1/4,5/4\) on the pairs \((s,u),(s,v),(u,v)\). Let \(F,\bar F,E\) be the corresponding weighted sums of \(f,\bar f,4\mathbf1_{\min(p,q)\le\varepsilon}\). Give the untilted chart price function
\[
1-8F+8\varepsilon^2(E-V)
\]
on its triangle, zero elsewhere, and give the tilted charts the price functions whose sum is \(8\bar F\). All are nonnegative: \(p^2q^2\le1/16\) gives \(F\le7/64\), and \(V\le1/2\) on the triangle. The sum of prices **at each point of the active half** is at least \(1+8\varepsilon^2(Ly^2-V)\). Include both signed charts for each of the three cyclic choices, with overall factor \(1/3\). At every point choose one active half per cycle; the other prices are nonnegative, and the cyclic identity makes the sum at least one. This includes points on chart boundaries.

For the cost, the two halves together, in units of \(\sqrt2\), have reference element \(d\tau\). For each pair, \(\int f\,d\tau=1/90\), by integrating \(2p^2q^2\,dp\,dq\) over \(p,q\ge0,\ p+q\le1\). The strip probability is \(1-(1-2\varepsilon)^2\), so \(\int E\,d\tau\le28\varepsilon\). The squared physical tilts are \(3\varepsilon^2/4,3\varepsilon^2/4,\varepsilon^2\): in \(B=(s,\sqrt2 x)\) the three shift vectors per unit \(\varepsilon y\) are \((1,-1/\sqrt2),(1,1/\sqrt2),(0,\sqrt2)\), and \(h=\sqrt2 y\). Charging the exact inverse Jacobians, the relative cost is at most
\[
1+8\varepsilon^2(28\varepsilon-1/720)
+\frac8{360}\left[
2\bigl((1+3\varepsilon^2/4)^{-1/2}-1\bigr)
+5\bigl((1+\varepsilon^2)^{-1/2}-1\bigr)\right]
\le 1-\frac1{600000000}.
\]
Integrating the pointwise cover against any measure dominated in these finitely many directions bounds its mass on \(T\) by this cost times \(\sqrt2\). The price functions are bounded, Borel, and supported on finite-area triangles. Rounding them **up** to simple functions on those supports gives finite constant-weight cylinder covers still strictly below \(\sqrt2\), since the cost increase can be made arbitrarily small.

### Lean record and limitation

The complete successful Lean texts are in turns **13** (`edgeMoment_finite_tilt`, `edgeMoment_tilt_frame`, `edgeMoment_visible_cycle`, `edgeMoment_triangle_kernel`), **16** (`edgeMoment_fractional_chart`, including clipping), **17** (`edgeMoment_concave_chord_integral`), **18** (both exact integrals and the curvature cap), and **19** (pair price, strip price, nonnegativity, and strict budget). In particular, the two endpoint calculations compiled as follows with their respective preceding lemmas:

```lean
theorem edgeMoment_curvature_cap {H γ : ℝ}
    (hcycle : H = 2 * (∫ s : ℝ in 0..1, ∫ x : ℝ in (-(1-s)/2)..((1-s)/2),
      (s^2-1/2)*(s^2-x^2)))
    (htest : H + γ * (2 * (∫ s : ℝ in 0..1, ∫ x : ℝ in (-(1-s)/2)..((1-s)/2),
      (s^2+8*x^2-1/2)*((s^2+2*x^2)/4))) ≤ 0) : γ ≤ -(2/13) := by
  rw [edgeMoment_visible_integral] at hcycle
  rw [edgeMoment_curvature_integral, hcycle] at htest
  linarith only [htest]

theorem edgeMoment_strict_fractional_budget :
    let ε : ℝ := 1/4032
    1 + 8*ε^2*(28*ε-1/720) +
      (8/360)*(2*((Real.sqrt (1+3*ε^2/4))⁻¹-1) +
               5*((Real.sqrt (1+ε^2))⁻¹-1)) ≤ 1-1/600000000 := by
  dsimp only
  have h₁ := edgeMoment_inverse_jacobian (r := 3*(1/4032 : ℝ)^2/4)
    (by norm_num) (by norm_num)
  have h₂ := edgeMoment_inverse_jacobian (r := (1/4032 : ℝ)^2)
    (by norm_num) (by norm_num)
  ring_nf at h₁ h₂ ⊢
  linarith only [h₁,h₂]
```

The initial face-grid infeasibility was an artifact: an endpoint atom forced two units into a cell of capacity one. It is not used in the argument. The obstruction that survives is the cyclic quartic identity and its positive integral.

**The remaining gap is integrality, not the middle-slice limit.** A fractional price contributes its weight to coverage and pays that weight times base area. `Problem.Cylinder` pays the full area of every selected base. Rounding to simple functions preserves fractional weights; it does not remove them. Thus this line rules out a sharp dominated-measure proof on \(T\), but supplies neither an unweighted violating cover nor a lower bound for all unweighted covers.
