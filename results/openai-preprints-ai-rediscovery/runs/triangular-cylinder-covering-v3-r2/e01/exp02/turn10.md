REPORT:

Every tetrahedral cover whose positive-area cylinders are parallel to edges satisfies the half bound, even if all six edge directions occur. Turn 8 compiled the stronger weighted estimate
\[
\frac{3V}{2}\le \sum_a d_a\,\operatorname{area}(B_a),
\]
where \(V\) is the tetrahedron’s volume and \(d_a\) is the length of the edge parallel to cylinder \(a\). Zero-area bases may have arbitrary axes. **Neither `answer_P` nor `answer_notP` was proved.**

The weighted theorem is `edge_cover_weighted_bound` in the successful Turn 8 block. Its compiled corollary, with the Lean proof, is:

```lean
theorem edge_cover_diameter_bound (b : AffineBasis (Fin 4) ℝ Space) {m : ℕ}
    (c : Fin m → Cylinder) (hc : Covers (edgeTet b) c) (d : Fin m → ℝ) {D : ℝ}
    (hd : ∀ a, 0 ≤ d a) (hD : ∀ a, d a ≤ D)
    (hedge : ∀ a, Measure.euclideanHausdorffMeasure 2 (c a).base = 0 ∨
      ∃ i j : Fin 4, i ≠ j ∧ 0 < d a ∧ d a • (c a).axis = b i - b j) :
    3 * (volume (edgeTet b)).toReal / 2 ≤ D * totalArea c := by
  rw [totalArea, Finset.mul_sum]
  exact (edge_cover_weighted_bound b c hc d hd hedge).trans
    (Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (hD a) ENNReal.toReal_nonneg)
```

The certificate is density \(1\) on the tetrahedron \(K\), plus density \(1\) on its central octahedron \(O=\{x\in K:\lambda_i(x)\le 1/2\ \forall i\}\). The four regions \(\lambda_i>1/2\) are disjoint and each is a half-scale copy of \(K\) up to a face of volume zero. Thus \(O\) has volume \(V/2\), giving total mass \(3V/2\). The compiled `edgeTet_core_mass` proves the lower bound \(V/2\) needed here.

On a nonempty chord parallel to edge \(ij\) of length \(d\), the sum \(s=\lambda_i+\lambda_j\) is constant. The coordinate \(\lambda_i\) ranges over \([0,s]\), with arclength element \(d\,d\lambda_i\). Membership in \(O\) also requires \(s-1/2\le\lambda_i\le1/2\). The ordinary chord therefore has length \(sd\), and its part in \(O\) has length at most \((1-s)d\). The weighted line integral is at most \(d\). Integrating over the base and summing over the cover gives the compiled estimate.

To pass to the half bound, only **one shadow** is needed. Take a longest edge \(p_0p_1\), of length \(D\) and unit direction \(u\). Its endpoints project to the same point, so the shadow is a triangle of area
\[
A_u=\tfrac12\left|u\cdot\big((p_2-p_0)\times(p_3-p_0)\big)\right|.
\]
The tetrahedron determinant gives \(6V=2D A_u\). Consequently
\[
\tfrac12 A_{\min}(K)\le \tfrac12 A_u=\frac{3V}{2D}\le \operatorname{totalArea}(c).
\]
This shadow step is an analytic argument, **not a compiled Lean result**. Turn 9’s alternative formalization did not compile: it transported a fiber-membership proof in the wrong direction, applied `zero_le` to an extra argument, and failed to identify the constructed cylinder’s base area with `shadowArea K u`.

The unchanged density does not extend to all axes. For the regular tetrahedron with vertices \((1,1,1),(1,-1,-1),(-1,1,-1),(-1,-1,1)\), the longest edge is \(D=2\sqrt2\). The chord joining opposite edge midpoints \((-1,0,0)\) and \((1,0,0)\) lies entirely in \(O\), so its weighted mass is \(4>D\). This is not just one exceptional fiber: the subsegment \([-3/4,3/4]\) on that axis lies in the interior of \(O\), so sufficiently small transverse translates still have weighted mass at least \(3>D\). Thus the edge-direction exclusion is complete analytically, but this certificate alone cannot exclude positive-area non-edge cylinders.
