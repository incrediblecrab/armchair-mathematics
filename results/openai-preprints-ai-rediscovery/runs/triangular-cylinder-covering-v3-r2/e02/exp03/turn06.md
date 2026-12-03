REPORT:

Neither `answer_P` nor `answer_notP` was proved. The exact search excluded all **998** tested score choices with three full-dimensional cells, for every affine image and every choice of axis for each cell. There is also an analytic exclusion of an infinite family: **if \(L_0=L_1\) or \(L_2=L_3\), the three-score construction cannot beat \(1/2\)**, with no bound on the real coefficients of \(L\). Two scalar lemmas in that argument compiled in Lean; the geometric argument is not formalized.

**Exact affine search.** Use a coordinate simplex \(\Delta\) of volume \(V=1/6\). Write \(d=(d_0,d_1,d_2,d_3)\) for a barycentric displacement, \(\sum_i d_i=0\), and \(\tau(d)=\sum_i(d_i)_+\). Write \(b_C(d)\) for the homogeneous brightness of a cell: its shadow area along \(d\) times the Euclidean length of the displacement in the coordinate chart.

If \(D=\operatorname{diam}(T\Delta)\), then \(\|Td\|\le D\tau(d)\): divide the positive and negative parts of \(d\) by \(\tau(d)\) to express \(Td/\tau(d)\) as the difference of two points of \(T\Delta\). The simplex brightness is \(b_\Delta(d)=3V\tau(d)\), since the inward area vector of face \(i\) is \(3V\nabla\lambda_i\). Applying this formula to \(T\Delta\), with equality in the diameter bound along a longest edge, gives \(A_{\min}(T\Delta)=3|\det T|V/D\). Since \(b_{TC}(Td)=|\det T|b_C(d)\), the cost ratio for one cell satisfies
\[
\frac{\operatorname{area}(\pi_{Td/\|Td\|}TC)}{A_{\min}(T\Delta)}
=\frac{D\,b_C(d)}{3V\|Td\|}
\ \ge\ \frac{2b_C(d)}{\tau(d)}.
\]
Thus one can minimize the right side *independently for each cell*. This is a relaxation of the shared six-variable optimization, but a lower bound of \(1/2\) from the relaxation already excludes a counterexample.

For a full-dimensional polyhedral cell it suffices to check crosses of facet normals. On each cone of fixed signs of the facet dot products, \(b_C\) is linear by the projection formula. The cone is pointed since the normals span the space. Decomposing a direction into extreme rays and using subadditivity of \(\tau\) shows that a lower bound on the rays holds on the cone. Each extreme ray lies on two independent facet-normal zero planes.

The enumeration used scores \(nS\cdot\lambda,-nS\cdot\lambda,L\cdot\lambda\), where \(S=(1,1,-1,-1)\), \(1\le n\le4\), \(L_i\in\{-3,\ldots,3\}\), and \(\gcd(n,L_0,L_1,L_2,L_3)=1\), modulo swaps within and between the two pairs. Cell vertices were obtained by exact triple-plane intersection and feasibility tests, and facet area vectors by rational planar hulls and the shoelace formula. The resulting sums of independent minima were:

| \(n\) | Strictly above \(1/2\) | Equal to \(1/2\) | Below \(1/2\) |
|---:|---:|---:|---:|
| 1 | 220 | 2 | 0 |
| 2 | 230 | 0 | 0 |
| 3 | 262 | 0 | 0 |
| 4 | 284 | 0 | 0 |

The smallest strict bound was \(85/169\). The equality choices were \(L=(-3,-3,2,2)\) and \(L=(-3,-2,2,2)\) at \(n=1\). Their minimizing axes are the \(01\) edge for the first cell and the \(23\) edge for the other two. Hence the relaxation is attained for both choices by transforming to a regular tetrahedron, where both edges are diameters. The unperturbed two-cell calibration gave \(1/4+1/4\).

**Continuous exclusion when a coefficient pair is equal.** By symmetry suppose \(L_2=L_3\). In the chart
\[
x=\lambda_0,\qquad y=\lambda_1,\qquad H=1-x-y,\qquad z=\lambda_3,
\]
all comparisons of scores depend only on \(x,y\). Consequently each cell \(C\) is a convex polygon in the quotient triangle \(x,y,H\ge0\), together with the *entire* fiber \(0\le z\le H\) over each point of that polygon.

Let \(O=\{\max_i\lambda_i\le1/2\}\) and \(\mu(C)=|C|+|C\cap O|\), using coordinate volume. I obtain
\[
                         b_C(d)\ \ge\ \tau(d)\mu(C)                 \tag{1}
\]
for every such cell and every direction. This is a cell inequality, not a pointwise chord bound for the density. Since four half-scale corner tetrahedra make up \(\Delta\setminus O\) up to null sets, \(\mu(\Delta)=3V/2\). The affine ratio bound above and (1) therefore give total ratio at least \(2\mu(\Delta)=1/2\).

Here are the details of (1). Integrating the density \(1+1_O\) over the complete \(z\)-fiber gives
\[
 W(x,y,H)=H+\mathbf1_{\{x,y\le1/2\}}\min(H,1-H).
\]
Indeed, the bonus interval additionally requires \(z,H-z\le1/2\). In particular \(W\le1\).

Normalize \(\tau(d)=1\). The cell facets consist of vertical walls and the two possible facets \(\lambda_2=0,\lambda_3=0\). Thus every nonzero facet-normal cross is vertical or satisfies \(d_2=0\) or \(d_3=0\). For the vertical direction, \(b_C(d)\) is the quotient polygon area, so \(W\le1\) suffices. In the other cases interchange \(\lambda_2,\lambda_3\) if needed to have \(d_3=0\); this chart change has absolute determinant one. Use quotient line coordinates \((t,s)\), with \(t\) in the direction \((d_x,d_y)\) and a transverse vector chosen so the coordinate determinant is one. On a fixed \(s\), the polygon cuts out a segment \(\gamma\). Forgetting \(t\) projects the cell onto \(0\le z\le\max_\gamma H\) there. The determinant normalization means its area in \((s,z)\) is the homogeneous brightness. It remains to show
\[
                       \int_\gamma W\,dt\le\max_\gamma H.           \tag{2}
\]

Here \(\max(|d_x|,|d_y|,|d_H|)=1\), because the three entries sum to zero and their positive parts sum to one. If \(|d_H|=1\), the segment length is at most \(\max_\gamma H\), proving (2). Otherwise exchange \(x,y\) and orient the segment so \(x\) increases at unit speed. Then \(y,H\) are nonincreasing. Write \(a\) for the starting \(x\), \(M\) for the starting \(H\), and \(m=rM\) for the ending \(H\). The case \(M=0\) is immediate.

Keeping \(a,M,m\) fixed, move the right endpoint to \(x=1-m\), so its \(y\) is zero. This can only increase the integral: at each old \(x\), the new linearly interpolated \(H\) is larger and \(y\) smaller. The bonus can turn on but not off, and both \(H\) and \(H+\min(H,1-H)=\min(2H,1)\) are nondecreasing in \(H\). The new length is \(L=1-a-rM\), and at \(t=x-a\) the normalized height is \(h=H/M=1-(1-r)t/L\).

It suffices to treat \(M\le1/2\). Indeed, for \(M>1/2\) replace \(M\) by \(1/2\) at fixed \(a,r\). This increases \(L\) and hence \(h\) at old \(t\). On the replacement segment \(y\le1/2\) throughout and \(H\le1/2\), so its normalized integrand is \(h(1+\mathbf1_{\{x\le1/2\}})\), an upper bound for the old normalized integrand.

For \(M\le1/2\) the normalized integrand is \(h(1+\mathbf1_{\{x,y\le1/2\}})\). There are only two starting positions to check:

- For \(a\ge1/2-M\), one has \(y\le1/2\) throughout. Increasing \(a\) shortens \(L\), decreases \(h\) at fixed \(t\), and shortens the bonus interval \(0\le t\le1/2-a\). Thus the maximum on this range is at \(a=1/2-M\).
- For \(0\le a\le1/2-M\), set \(Y=1-M-a\), \(k=M-m\), and \(E=1/2-m\), so \(L=Y+k\). In the reversed parameter \(u=1-t/L\), one has \(y=Yu\), \(x=1-m-Lu\), and \(h=r+(1-r)u\). The bonus interval is \(E/L\le u\le1/(2Y)\); it is nonempty since \(y\le1/2\) when \(x=1/2\). The normalized integral is therefore
\[
 R(Y)=\frac{L(1+r)}2+
 r\left(\frac{L}{2Y}-E\right)
 +(1-r)\left(\frac{L}{8Y^2}-\frac{E^2}{2L}\right).
\]
It is convex in \(Y\): its second derivative is
\[
 \frac{rk}{Y^3}+(1-r)\left(\frac1{4Y^3}+\frac{3k}{4Y^4}
                                  -\frac{E^2}{(Y+k)^3}\right)\ge0,
\]
using \(0\le E\le1/2\) and \(k\ge0\). Its maximum is consequently at \(a=0\) or \(a=1/2-M\).

At \(a=0\) the bonus interval in \(t\) is \([L(1/2-M)/(1-M),\,1/2]\); at \(a=1/2-M\) it is \([0,M]\). Integrating the affine \(h\) gives precisely the two expressions bounded by the compiled Lean lemmas below. This proves (2), and integrating in \(s\) and using the extreme-ray argument proves (1).

```lean
set_option maxHeartbeats 1000000 in
theorem fiberSegment_start_zero (M r : ℝ) (hM : 0 ≤ M) (hM' : M ≤ 1/2)
    (hr : 0 ≤ r) (hr' : r ≤ 1) :
    let L := 1 - M*r
    let x := L*(1/2-M)/(1-M)
    L*(1+r)/2 + 1/2 - x - (1-r)*(1/4-x^2)/(2*L) ≤ 1 := by
  let L := 1 - M*r
  let x := L*(1/2-M)/(1-M)
  let R := L*(1+r)/2 + 1/2 - x - (1-r)*(1/4-x^2)/(2*L)
  change R ≤ 1
  have hs : 0 ≤ 1-r := by linarith
  have ht : 0 ≤ 1-2*M := by linarith
  have hu : 0 < 1-M := by linarith
  have hmr : M*r ≤ M := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hr' hM
  have hL : 0 < L := by dsimp only [L]; linarith
  have hn : 1-M*r ≠ 0 := ne_of_gt hL
  let B := 4*(1-2*M)^3 + (4+3*(1-r))*(2*M)*(1-2*M)^2
    + ((4+6*(1-r)+3*(1-r)^2)/4)*(2*M)^2*(1-2*M)
    + ((1-r)^2/4)*(2*M)^3
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hid : (1-R)*(8*(1-M)^2*L) = (1-r)*B := by
    dsimp only [R, x, L, B]
    field_simp [ne_of_gt hu, hn] <;> ring
  have hf : 0 < 8*(1-M)^2*L := by positivity
  by_contra! hh
  have hneg := mul_neg_of_neg_of_pos (show 1-R < 0 by linarith only [hh]) hf
  rw [hid] at hneg
  exact (not_lt_of_ge (mul_nonneg hs hB)) hneg

set_option maxHeartbeats 1000000 in
theorem fiberSegment_start_half (M r : ℝ) (hM : 0 ≤ M) (hM' : M ≤ 1/2)
    (hr : 0 ≤ r) (hr' : r ≤ 1) :
    let D := 1/2 + M*(1-r)
    D*(1+r)/2 + M - (1-r)*M^2/(2*D) ≤ 1 := by
  let D := 1/2 + M*(1-r)
  let R := D*(1+r)/2 + M - (1-r)*M^2/(2*D)
  change R ≤ 1
  have hs : 0 ≤ 1-r := by linarith
  have ht : 0 ≤ 1/2-M := by linarith
  have hu : 0 ≤ 2-r := by linarith
  have hD : 0 < D := by dsimp only [D]; positivity
  have hn : (1/2 : ℝ) + M*(1-r) ≠ 0 := ne_of_gt hD
  let B := (1-r)^3/4 + (1/2-M) *
    (r*(2-r) + (1/2+M)*((1-r)+(1+r)*(1-r)^2))
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hid : (1-R)*(2*D) = B := by
    dsimp only [R, D, B]
    field_simp [hn] <;> ring
  have hf : 0 < 2*D := by positivity
  by_contra! hh
  have hneg := mul_neg_of_neg_of_pos (show 1-R < 0 by linarith only [hh]) hf
  rw [hid] at hneg
  exact (not_lt_of_ge hB) hneg
```

**Remaining obstruction.** With both coefficient pairs unequal, the score comparisons can cut a fiber partway along its length. Neither the full-fiber formula for \(W\) nor the facet-cross classification used in (2) then applies. In 24,372 additional numerically sampled three-cell partitions, no independent sum fell below \(1/2-10^{-8}\), and no cell violated the proposed mass bound by more than \(10^{-8}\). That supports investigating (1) for the remaining score cells, but is not a certificate. The equal-pair branch is exhausted as a counterexample search; even excluding every remaining score choice would exclude only this construction, not prove `P`.
