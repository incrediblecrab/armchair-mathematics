REPORT:

**Neither `answer_P` nor `answer_notP` is proved.** The search produced no one-fold counterexample. It did produce an exclusion: **if the two matched opposite edges of a tetrahedron both realize its diameter, then those edge directions and any two additional directions cannot give a counterexample**, even with arbitrary disconnected Borel bases. The exclusion does not require a common median-triangle certificate. Its metric lemmas compiled in Lean; the geometric assembly below is on paper.

**Proof of the exclusion.** Scale the diameter to one. Write the tetrahedron, up to translation, as
\[
z=tc+xu+yv,\qquad 0\le t\le1,\qquad |x|\le(1-t)/2,\quad |y|\le t/2,
\]
where \(u,v\) are the two unit edge vectors and \(c\) joins their midpoints. Put \(J=|\det(c,u,v)|=6V\). The target is \(J/4\): for a unit direction \(w\), if \(d_i=\partial_w\lambda_i\) are its barycentric derivatives, summing projected visible facet areas gives \(3V\sum_{d_i>0}d_i\). Indeed, facet \(i\) has area \(3V\|\nabla\lambda_i\|\). Also \(w=\sum_i d_i v_i\), where \(v_i\) are the vertices and \(\sum_i d_i=0\). Thus \(w\) is \(\sum_{d_i>0}d_i\) times a difference of two points of the tetrahedron. This sum is at least one, with equality along a diameter edge.

Write
\[
g=\langle u,v\rangle,\quad l=\langle c,u\rangle,\quad r=\langle c,v\rangle,\quad
G=\begin{pmatrix}1&g\\g&1\end{pmatrix},\qquad H(P)=P^\mathsf TGP .
\]
Nondegeneracy gives \(|g|<1\). For \(s=\pm1\), the two squared cross-edge lengths
\[
\|c\|^2+(1+sg)/2\ \pm(l+sr)
\]
lie in \([0,1]\). Averaging their upper bounds gives \(\|c\|^2\le(1-|g|)/2\). Their lower bounds then give \(|l+sr|\le 1+sg\). Consequently \(z_0=-G^{-1}(l,r)^\mathsf T\) belongs to the diamond \(|z_{01}|+|z_{02}|\le1\): its coordinate sum and difference are \(-(l\pm r)/(1\pm g)\).

Represent each nonhorizontal additional axis by \(w_i=c+p_i u+q_i v\), and set \(P_i=(p_i,q_i)\). Choose \(n\ne0\) such that \(P_i^\mathsf TGn\le0\) for both axes. This is possible for two covectors: take a perpendicular to the first nonzero one and choose its sign for the other. The ray from \(z_0\) along \(n\) meets the diamond boundary at \(d=(a,b)=z_0+\tau n\), \(\tau\ge0\). Put \(k=|a|\), so \(|b|=1-k\). Since \(2gab\ge-2|g|k(1-k)\),
\[
H(d)-(1-g^2)(k-\tfrac12)^2
\ge \frac{1-|g|}{2}+(1+|g|)^2(k-\tfrac12)^2
\ge \|c\|^2 .
\]
Expanding \(H(P_i-d)\) and using \(-2\tau P_i^\mathsf TGn\ge0\) now gives the key inequality
\[
Q_i:=H(P_i-d)-(1-g^2)(k-\tfrac12)^2
\ \ge\ H(P_i)+2lp_i+2rq_i+\|c\|^2=\|w_i\|^2.
\]

Use the following density with respect to **physical volume**, restricted to the tetrahedron:
\[
R(t)=\frac{(1-k)(1-t)+kt}{2},\qquad
(X,Y)=(x,y)-(t-\tfrac12)d,\qquad
F=(1-g^2)R(t)^2-H(X,Y).
\]
Set the density to \(1/(\pi\sqrt F)\) for \(F>0\), and to zero otherwise. Completing the square gives
\[
F=(1-g^2)(R^2-Y^2)-(X+gY)^2.
\]
Thus the full \(X\)-line integral is one for \(|Y|<R\) and zero otherwise, by the arcsine integral. The same holds with \(X,Y\) exchanged.

For \(t<1/2\), the ellipse's \(x\)-support fits inside the tetrahedron's \(x\)-interval, while its \(y\)-support contains the tetrahedron's \(y\)-interval. The two comparisons follow from
\[
(1-t)/2-R=k(1/2-t),\qquad R-t/2=(1-k)(1/2-t),
\]
which are exactly the absolute center displacements. Above \(1/2\) the inclusions reverse. Therefore the clipped mass in \(dx\,dy\) is \(\min(t,1-t)\); interval endpoints have zero measure. The total physical mass is
\[
J\int_0^1\min(t,1-t)\,dt=J/4.
\]

Along a line in direction \(w_i\), \(F\) is quadratic in \(t\) with leading coefficient \(-Q_i\). The integral of the density in \(dt\), even before clipping, is at most \(1/\sqrt{Q_i}\): complete the square and apply the same arcsine integral. Physical arclength is \(\|w_i\|\,dt\), so the arclength integral is at most one. For **every** horizontal direction \(p u+q v\), the corresponding quadratic coefficient is \(-H(p,q)=-\|p u+q v\|^2\), giving the same conclusion. This includes both matched edges.

By Fubini in orthogonal line coordinates, each allowed cylinder therefore captures mass at most its base area. A cover captures all \(J/4\), proving the exclusion. In fact the argument allows any number of additional slopes whose transformed covectors lie in one closed halfplane through the origin; two always do.

**Lean status.** The exact proof texts of `sweptCone_diamond_floor`, `sweptCone_ray_cross`, and `sweptCone_halfplane` are in turn 9; `sweptCone_metric_origin` and `sweptCone_two_covectors` are in turn 10. Both blocks compiled. The central compiled lemma, using the other turn-9 declarations, was:

```lean
theorem sweptCone_halfplane (g l r c a b u v : ℝ)
    (hab : |a| + |b| ≤ 1) (hl : a+g*b = -l) (hr : b+g*a = -r)
    (hc : c ≤ (1 - |g|)/2) (huv : u ≠ 0 ∨ v ≠ 0) :
    ∃ x y : ℝ, |x| + |y| = 1 ∧ ∀ p q : ℝ,
      (p+g*q)*u + (q+g*p)*v ≤ 0 →
      c + p^2 + q^2 + 2*g*p*q + 2*l*p + 2*r*q ≤
        (p-x)^2 + 2*g*(p-x)*(q-y) + (q-y)^2 - (1-g^2)*(|x| - 1/2)^2 := by
  obtain ⟨t,ht,he⟩ := sweptCone_ray_cross a b u v hab huv
  refine ⟨a+t*u,b+t*v,he,?_⟩
  intro p q hpq
  have H := sweptCone_diamond_floor g _ _ he
  have H' := mul_nonpos_of_nonneg_of_nonpos ht hpq
  have hl' : l = -(a+g*b) := by linarith
  have hr' : r = -(b+g*a) := by linarith
  rw [hl',hr']
  nlinarith only [H,H',hc]
```

Turn 12 also compiled the exact scalar plane-section maximum `fourAxisSection_max`: for positive successive vertex-height gaps \(A,B,C\), the maximum of the specified section-density formula is \(1/[2(A+2B+C)]\). In turn 19 Lean accepted the arcsine integral, general quadratic line integral, ellipse marginal, clipped marginal, and oblique line bound. **That block did not compile as a whole**: the final rectangle-mass proof left the equality between `ENNReal.ofReal Real.pi * ENNReal.ofReal (W + W)` and `ENNReal.ofReal Real.pi * ENNReal.ofReal (W * 2)`. The remaining goal is a `mul_two` rewrite, not rerun. The physical-coordinate projection and cover argument was not formalized.

**Search results and remaining gap.** Across 54 clipped-pixel runs, the largest numerical fractional edge saving divided by true oblique cost was \(0.871049504\); a strict improvement requires a ratio greater than one. The apparent gains from discounted oblique prices were not gains at actual prices. Independently, turn 4 integer-checked line budgets for six regular-tetrahedron direction pairs. Turn 7 checked four simultaneous oblique budgets on the \(n=10\) offset lattice: the largest line load was \(3000018/10^7\), below \(1/\sqrt{11}\) by exact squaring.

The diameter-edge hypothesis matters: for shorter matched edges, the cross-edge constraints no longer imply \(\|c\|^2\le(1-|g|)/2\), so the displayed proof of \(Q_i\ge\|w_i\|^2\) stops there. With unequal edges, a search over asymmetric ellipses and free correlations left 263 of 1,064,960 sampled pairs uncertified on the parameter grid. Continuous optimization found certificates for the selected worst cases, but was numerical and did not test every remaining pair. **The proposed counterexample search is ruled out for two opposite diameter edges; it remains unresolved for shorter matched edges and does not decide \(P\).**
