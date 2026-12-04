REPORT:

**Neither `answer_P` nor `answer_notP` was proved.** Turn 7 compiled with exit code 0. Its main Lean result is a sharp inequality for covers of the bilinear sheet: if measurable bases \(X,Y,Z\) in the \(xz,yz,xy\) charts cover \((x,y,xy)\) for every \(0\le x,y\le1\), then
\[
|X|+|Y|+\tfrac12|Z|\ge \tfrac7{24}.
\]
The affine consequence is that every cover of \(AH\) using the three transformed coordinate axes costs **at least \(\tfrac7{12}A_{\min}(AH)\)**. The sheet inequality and scalar estimates are Lean-checked; their application to affine images of `Problem.Cylinder` is an informal argument below.

**Sheet certificate.** The barycentric coordinates of \((x,y,z)\) in \(H\), in the stated vertex order, are \(1-x-y+z,x-z,y-z,z\). At \(z=xy\) these are \((1-x)(1-y),x(1-y),(1-x)y,xy\), so the entire sheet lies in \(H\). Give it parameter density \(m(x,y)=\min(x,y,\tfrac12)\). The \(xz\) projection \((x,y)\mapsto(x,xy)\) has Jacobian \(x\) and is injective for \(x>0\). Since \(m\le x\), the sheet mass captured by \(X\) is at most \(|X|\). Interchanging \(x,y\) gives the bound \(|Y|\); \(m\le\tfrac12\) gives the bound \(|Z|/2\). The covered mass is
\[
\int_0^{1/2}(1-s)^2\,ds=\tfrac7{24},
\]
because the parameter region where \(m\ge s\) is \([s,1]^2\) for \(0<s\le1/2\).

The constant is sharp **for the sheet**, not necessarily for \(H\). Take
\[
X=Y=\{(t,z):0\le t\le\tfrac12,\ t^2\le z\le t\},\qquad
Z=[\tfrac12,1]^2.
\]
If \(\min(x,y)\le1/2\), the chart corresponding to the smaller coordinate covers the graph point; otherwise \(Z\) covers it. The weighted cost is \(2\int_0^{1/2}(t-t^2)\,dt+1/8=7/24\). This cover misses \((1/4,1/4,0)\in H\).

The full checked Lean source, including the Fubini proof `incidentGraph_area`, is the Turn 7 block. Its tetrahedron corollary is:

```lean
theorem incidentSheet_area (X Y Z : Set (ℝ × ℝ))
    (hX : MeasurableSet X) (hY : MeasurableSet Y) (hZ : MeasurableSet Z)
    (cover : ∀ x y z : ℝ, x ∈ Icc (0:ℝ) 1 → y ∈ Icc (0:ℝ) 1 →
      max 0 (x+y-1) ≤ z → z ≤ min x y → (x,z) ∈ X ∨ (y,z) ∈ Y ∨ (x,y) ∈ Z) :
    ENNReal.ofReal (7/24:ℝ) ≤ volume X + volume Y + ENNReal.ofReal (1/2:ℝ) * volume Z := by
  apply incidentGraph_area X Y Z hX hY hZ
  intro x y hx hy
  exact cover x y (x*y) hx hy (incidentSheet_height hx hy).1 (incidentSheet_height hx hy).2
```

**Affine transfer.** Put \(d=|\det A|>0\) and let \(D\) be the longest edge length of \(AH\). For a coordinate axis \(e_i\), the map from its reference base plane to the physical base plane is \(p\mapsto\pi_{Ae_i/\|Ae_i\|}(Ap)\). Its area multiplier is \(d/\|Ae_i\|\): take the determinant of the two transformed coordinate tangent vectors with \(Ae_i/\|Ae_i\|\); projecting the tangents does not change this determinant. Pull back the physical bases by these plane bijections and merge each direction by union. Merging does not increase cost. Both \(Ae_x,Ae_y\) are edges, while \(Ae_z=(A(1,1,1)-Ae_x)-Ae_y\) is a difference of two edge vectors. Thus the respective norm bounds are \(D,D,2D\), giving
\[
\mathrm{totalArea}\ \ge\ \frac dD\bigl(|X|+|Y|+|Z|/2\bigr)
\ \ge\ \frac{7d}{24D}.
\]
For the claimed comparison it suffices to project along a longest edge. Its endpoints project to one point, leaving a triangle of area \(3\operatorname{vol}(AH)/D=d/(2D)\), by the scalar triple product. Hence \(A_{\min}(AH)\le d/(2D)\), which gives the stated \(7/12\) bound without needing the reverse shadow inequality.

**The strict margin survives tilting the axes.** More precisely, the same sheet excludes covers with *any number of distinct directions* \(Aq\), provided each \(q\), up to a nonzero scalar, is of one of these forms:
\[
(1,b,c),\quad |b|+|c|\le1/128;\qquad
(a,1,c),\quad |a|+|c|\le1/128;\qquad
(a,b,1),\quad |a|+|b|\le1/128 .
\]
Restrict the parameter square to \([1/8,1]^2\). Its remaining \(m\)-mass is
\[
\tfrac18(1-\tfrac18)^2+\int_{1/8}^{1/2}(1-s)^2\,ds=\tfrac{71}{256}.
\]
Write \(L(q)=|q_x|+|q_y|+2|q_z|\), so \(\|Aq\|\le D L(q)\). The checked lemmas `incidentTilt_edge` and `incidentTilt_vertical`, with \(x,y\) interchanged for the second cone, give on the trimmed square
\[
|q_z-q_xy-q_yx|\ \ge\ \tfrac{12}{13}m(x,y)L(q)>0 .
\]
The projected sheet is injective there: if two parameters have the same projection, the difference of their graph points is \(tq\). The exact secant identity `incidentTilt_secant` gives
\[
t\bigl(q_z-q_x(y_1+y_0)/2-q_y(x_1+x_0)/2\bigr)=0 .
\]
The midpoint is still in the trimmed square, so the factor in parentheses is nonzero and \(t=0\).

The physical projection Jacobian is \(d|q_z-q_xy-q_yx|/\|Aq\|\), by the same triple-product computation with sheet tangents \((1,0,y),(0,1,x)\). It therefore dominates \((d/D)(12/13)m\). By injectivity and planar change of variables, each physical base costs at least the mass it captures for this single density, irrespective of which cone its direction belongs to. Summing yields
\[
\mathrm{totalArea}\ \ge\ \frac dD\frac{12}{13}\frac{71}{256}
=\frac dD\frac{213}{832}
>\frac d{4D}\ \ge\ \frac12 A_{\min}(AH).
\]
Turn 7 checked the trimmed mass, both pointwise estimates, the secant identity, and the strict rational comparison. It did not formalize this last geometric change-of-variables argument end to end.

**Limitation.** The sheet does not control arbitrary axes. For \(q=(1,1,1)\), its projected Jacobian vanishes along \(x+y=1\), where the chosen density is positive near \((1/2,1/2)\). A parameter disk of radius \(r\) there has mass of order \(r^2\), but projected area at most of order \(r^3\), since the Jacobian on the disk is \(O(r)\). Thus no finite uniform base-area bound works for this density in that direction. This is an obstruction to the certificate, not a counterexample to \(P\).
