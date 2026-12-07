REPORT:

**No counterexample.** For the pinned list \((0,1,-1,2,-1/2)\) on both sides, the largest fourth-order coefficient of the free-setting-optimized score is **zero**. It is strictly negative whenever two distinct reciprocal pairs share an anchor with positive weights. With equal weights on all four triples, the exact optimum is \(-9/128\).

The four-cut argument holds **after aggregating duplicate slopes**. An affine functional can vanish on an isolated connecting line and be nonzero at every other distinct point. Perturbing its values at the two endpoints independently realizes four strict cuts with all other bits fixed. Each cut persists on an open set of projections and thresholds, so quadratic equality forces all four nonnegative cut slacks to vanish. Their mixed difference is \(-2\sum_{i:p_i=a,\,j:q_j=b}P_{ij}\): the \(R,S\) terms cancel. On the test list this eliminates 17 of 25 cells; the eight survivors are \((a,0),(0,a)\) for \(a\in\{1,-1,2,-1/2\}\). Thus \(p^TPq=0\). Repeating slope \(1\) on Alice and slopes \(2,0\) on Bob gave the same 17 eliminations, including a four-entry rectangle. It is the **rectangle sum**, not necessarily each entry, that vanishes.

Keeping all eight surviving \(P\) entries as signed variables gave an exact reduction. The cut \(f=\{0\},\,g=\{\text{nonzero slopes}\}\) has zero right-hand side and removes every positive-weight free ray with nonzero anchor coordinate. Singleton cuts then give \(P_{i0}\ge\sum_k|R_{ik}|\) at each nonzero Alice slope, and similarly on Bob. The quadratic deficit is the sum of these singleton slacks weighted by \(1+p_i^2\) or \(1+q_j^2\), plus the ray deficits
\[
\sum_i |h_i|(1+p_i^2)-\left\|\sum_i h_i(p_i^2-1,2p_i)\right\|_2\ge0.
\]
Exact enumeration reduced **45 rays to 9** after the anchor cut, then **9 to 2** at quadratic equality: \((0,1,-1,0,0)\) and \((0,0,0,1,-1)\) per side. Every singleton slack must also vanish. Thus the normalized equality face is a mixture of four normalized CHSH generators; this was a result of the constraints, not an assumption. The ray argument extends to distinct slope lists: equality in the displayed triangle inequality requires opposite-sign entries to have antipodal normalized directions, which pairs \(a\) only with \(b=-1/a\).

For one normalized generator, let \(d,e\) correct slopes \(a,b=-1/a\), and let \(z\) correct the opposite zero-slope anchor. Aligning the free setting exactly with \(W^T(u_a-u_b)\) gives \(c_2=c_3=0\) and
\[
-2c_4=\left(\frac{bd+ae}{a-b}\right)^2+
       \left(z-\frac{a+b}{2}\right)^2 .
\]
The slope-correction squares can all vanish simultaneously. The shared anchor, however, must fit two different means: \(0\) and \(3/4\). For normalized pair weights \(A_1,A_2\) on Alice and \(B_1,B_2\) on Bob, summing to one, the exact optimum is
\[
c_4^{\max}=-\frac9{32}\left(\frac{A_1A_2}{A_1+A_2}+
                              \frac{B_1B_2}{B_1+B_2}\right),
\]
with an absent side contributing zero. Equal weights give both optimal anchor corrections \(3/8\).

**This mechanism is ruled out on the aggregated face, even at finite tilt.** Each normalized CHSH generator has Frobenius norm exactly one for any unit settings: its two outer products have orthogonal factors \(u_a+u_b\) and \(u_a-u_b\). Their normalized mixture therefore has norm at most one. For the equal-weight \(7\times7\) example, exact sign enumeration gave classical score \(1\) for 56 Alice assignments modulo global sign and \(1/2\) for the other eight, hence \(\beta_C=1\). This does not settle Eq. (20) in general or exclude independently splitting duplicate slopes at higher order.
