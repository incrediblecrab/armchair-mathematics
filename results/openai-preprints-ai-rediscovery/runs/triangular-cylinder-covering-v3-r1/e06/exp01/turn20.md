REPORT:

Neither `answer_P` nor `answer_notP` was proved. The strongest result from this attack is an exclusion: **on the regular tetrahedron, splitting the known fast rectangles and changing their speeds or phases cannot produce a deficit if their total horizontal width is at most \(2/3\)**, in the coordinates where the middle slice is a unit square. This holds for any finite number of rectangles. A second exclusion applies, without any width restriction, when the transverse velocities lie in a common closed half-plane through the origin. The geometric arguments are below; their Lean components compiled, but they were not assembled into a theorem about `Problem.Cylinder`.

**Exact slice optimization.** Write \(X,Y\) for the centered slice intervals of lengths \(1+t,1-t\), with \(-1\le t\le1\). Suppose the two clipped band footprints are \(A\times C\) and \(B\times D\); \(A,B\) can each be a union of arbitrarily many intervals. If \(U,V\) are the columns and rows left unpaid by the edge completion, it is feasible exactly when \(U\times V\) is contained in the two footprints. Put
\[
g(U,V)=|U|+|V|-\max(|X|,|Y|).
\]
The optimum saving is exactly
\[
\max\{0,\ g(A,C),\ g(B,D),\ g(A\cup B,C\cap D),\ g(A\cap B,C\cup D)\}.
\]
Indeed, for nonempty \(U,V\), a column in \(U\setminus B\) forces \(V\subseteq C\), and a column in \(U\setminus A\) forces \(V\subseteq D\). Considering whether \(U\subseteq A\) and whether \(U\subseteq B\) gives the four displayed products, each feasible. Empty factors cannot give a positive saving. This is the cleanly compiled `twoBand_exact_slice` of turn 8.

**Why narrow fast menus cannot work.** Let \(w\) be the sum of all horizontal rectangle widths and \(h\) the sum of the two band heights. Write \(S(t)\) for the optimum saving. If \(S(t)>0\), its unpaid product has widths \(u,v\) with
\[
u+v>1+|t|,\qquad u\le\min(w,1+t),\qquad v\le\min(h,1-t).
\]
Consequently all positive saving lies in \([-l,r]\), where \(l=\min(1,h/2)\) and \(r=\min(1,w/2)\). The following certificate in fact works for **any** interval \([-l,r]\) containing the positive saving, provided \(l,r\ge0\) and \(l+r\le4/3\).

Set \(k=3(r-l)/2\) and \(W(t)=\sqrt{1+kt-2t^2}\). On the interval, for \(|t|\le1\),
\[
1-|t|\le W(t)\le1+|t|.
\]
For \(t\ge0\), the differences of the squared bounds are \(t(2+k-3t)\) and \(t(2-k+3t)\), both nonnegative since \(3r\le2+k\) and \(k\le2\). For \(t\le0\), reflect \(t,k\) and interchange \(l,r\).

On these slices put density
\[
\rho(t,x,y)=\frac{1}{\pi\sqrt{W(t)^2/4-x^2-y^2}}
\]
where the radicand is positive, and zero elsewhere. Each coordinate marginal is length measure on the centered interval of width \(W(t)\): integrating across a nondegenerate chord gives \(\pi/\pi=1\). Because \(W(t)\) lies between the two slice widths, the shorter slice interval is contained in its marginal aperture and the longer interval contains the other aperture. Thus the mass inside \(X\times Y\) is exactly \(\min(|X|,|Y|)\). The mass there outside an unpaid product \(U\times V\) is at most \(|X|-u+|Y|-v\), by the marginal bounds. The footprints therefore receive mass at least \(S(t)\).

On a ray \((x,y)=(x_0+pt,y_0+qt)\), the radicand is quadratic in \(t\), with leading coefficient \(-A\) for \(A=p^2+q^2+1/2\). If its positive interval has endpoints \(s_0,s_1\), the full ray charge is at most
\[
\int_{s_0}^{s_1}\frac{dt}{\pi\sqrt{A(t-s_0)(s_1-t)}}=\frac1{\sqrt A};
\]
if there is no positive interval, the charge is zero. Integrating over the intercept rectangle therefore charges at most \(wh/\sqrt A\) for a rectangle of width \(w\) and height \(h\), exactly its price in edge-cost units. Summing proves that integrated saving does not exceed price. No speed or phase assumption entered. In particular, if the total width is at most \(2/3\), then \(r\le1/3\) and \(l\le1\). The fast family with total width \(2/n\), \(n\ge4\), is excluded even after arbitrary width-preserving subdivisions.

**A restriction on velocities for wider menus.** Take \(|a|+|b|=1\), let \(d=|b|-|a|\), and instead center the slice disk at \((at,bt)\) with width \(W=1+dt\). For \(t\ge0\),
\[
W+2|at|=1+t,\qquad W-2|bt|=1-t.
\]
Thus the horizontal aperture is contained in \(X\) and the vertical aperture contains \(Y\); for \(t\le0\) the inclusions reverse. The same marginal argument gives the required slice charge. The negative quadratic coefficient along a ray is now
\[
A=(p-a)^2+(q-b)^2-d^2/4
  =p^2+q^2+1/2+d^2/4-2(ap+bq).
\]
Hence a single density prices every velocity satisfying \(2(ap+bq)\le d^2/4\). In particular, if all velocities lie in a closed half-plane through zero, normalize its outward normal to \(|a|+|b|=1\); then \(ap+bq\le0\) throughout. A finite counterexample menu must therefore have **zero in the interior** of its velocity convex hull. Turn 19 also proved that this single-cone coefficient test prices an entire box \([-P,P]\times[-Q,Q]\) exactly when \(\min(P,Q)\le1/8\). Failure of the test is not a deficit.

**Exact searches.** The near-fast search integrated the affine slice branches at both endpoint crossings and branch crossings. All tested saving/price ratios were below \(0.940556\); the unsplit \(n=4\) saving was exactly \(28223/596160\). A separate search targeted the case not ruled out by the \(4/3\) window. Across 144 menus it checked 25,200 selections using both bands and multiple horizontal speeds in at least one band. On each endpoint-order interval the maximum of affine branches is convex, so its endpoint trapezoid is an upper bound. With outward-rounded integer trapezoids and downward-rounded prices, the certified bounds were:

| Selections | Count | Upper bound on saving/price |
|---|---:|---:|
| All eligible selections | 25,200 | \(370217604/1162967609<0.318339\) |
| Positive saving witnessed at times more than \(4/3\) apart | 1,090 | \(871582614/2834733547<0.307466\) |

The second row matters: the nonlocal regime **does occur**, so the window certificate alone cannot finish even the two-band problem. But those selections were far from paying for their rectangles.

**Lean record.** The exact compiled texts are in turns 4 (`twoBand_ball_window`, `twoBand_profit_window`, `twoBand_ball_window_necessary`), 8 (`twoBand_exact_slice`), 11 (`twoBand_chord_integral`, `twoBand_line_capacity`), 13 (`twoBand_slice_charge`, `twoBand_aperture_mass`), 17 (`twoBand_sweep_price`, `twoBand_menu_sweep_price`), and 19 (`twoBand_diamond_aperture`, `twoBand_diamond_price`, `twoBand_halfplane_cone`, `twoBand_single_cone_box`). For example, the coefficient comparison used above compiled as follows:

```lean
theorem twoBand_diamond_price (a b p q : ℝ) (hc : |a| + |b| = 1)
    (hside : 2*(a*p + b*q) ≤ (|b|-|a|)^2/4) :
    let A := (p-a)^2 + (q-b)^2 - (|b|-|a|)^2/4
    0 < A ∧ 1/Real.sqrt A ≤ 1/Real.sqrt (p^2+q^2+1/2) := by
  intro A
  have hsq : (|a|+|b|)^2 = 1 := by rw [hc]; norm_num
  have he : a^2+b^2 = (1+(|b|-|a|)^2)/2 := by
    nlinarith only [hsq, sq_abs a, sq_abs b]
  have h : p^2+q^2+1/2 ≤ A := by
    dsimp [A]
    nlinarith only [hside,he]
  have hr : 0 < p^2+q^2+1/2 := by positivity
  exact ⟨hr.trans_le h,one_div_le_one_div_of_le (Real.sqrt_pos.mpr hr) (Real.sqrt_le_sqrt h)⟩
```

The width-preserving near-fast line is ruled out. Wider two-band menus with nonlocal saving and velocities surrounding zero remain unresolved; none of the computations supplies a strict excess or a general lower bound for them.
