REPORT:
No counterexample. **Every realizable mixture in this family has only negative real zeros through rank 40, for every prime power \(q\).** In rank 6 the sharp supremum of the collision ratio is \(4/5\), strictly below the threshold \(1\) for a nonreal pair. Mixing collinear and spanning patterns can approach that supremum but cannot cross it.

**Rank-6 certificate.** Write \(\Gamma=A+Bt+Ct^2\). For every pattern mixture, the exact computation gives
\[
2(q-1)B>5A+(q-1)^2C.
\]
Thus \(B^2>5AC\), so the discriminant satisfies \(B^2-4AC>AC>0\). The bound is sharp: for odd \(q\), fill half the affine planes completely and retain exactly one full affine line in each remaining plane. The leading terms of \(2(A,B,C)\) are \((q^{15},5q^{14},5q^{13})\), giving \(4AC/B^2\to4/5\).

The certificate covers arbitrary subsets, not just enumerated masks. Put \(N=q(q+1)\), and let \((m,e,b,c,d)\) record holes, empty lines, lines of occupancy at most one, and plane correction \(c+dt\). For spanning patterns the signature is the average, over affine lines of occupancy \(j\), of
\[
\bigl(q(q-j),\,N\mathbf1_{j=0},\,N\mathbf1_{j\le1},\,0,\,0\bigr).
\]
Only \(j=0,1,2,q\) are needed, by affinity for \(j\ge2\). Empty, singleton, collinear-pair and full-line patterns supply four more vertices; intermediate collinear sizes interpolate. At **each of these eight vertices**, substituting the corrections into \(2(q-1)B-5A-(q-1)^2C\) gives a polynomial in \(q-2\) with strictly positive coefficients. The smallest coefficient across all eight was \(4\), and the smallest constant was \(77{,}704\). Affinity proves the inequality for every mixture.

**Independent inversion on an extremal mixed example.** At \((r,q)=(6,3)\), all 203,490 signature multisets gave 81,611 distinct gamma polynomials. Among the 127,752 multisets containing both a collinear pattern of size at least two and a spanning pattern, the same example maximized \(4AC/B^2\) and minimized the discriminant. Normalize the first four coordinates of each eligible plane to \((1,a,b,c)\); in lexicographic order of \((a,b,c)\in\{1,2\}^3\), use masks \((0,0,0,0,0,0,3,11)\), with bit \(3u+v\) retaining affine point \((u,v)\). Direct kernel inversion on its lattice gave
\[
\begin{aligned}
H^*\ \text{(constant first)}&=(10215315,80429175,202232274,202232274,80429175,10215315),\\
\Gamma&=10215315+29352600t+12021324t^2,\\
B^2-4AC&=370368681251760.
\end{aligned}
\]

**Higher ranks.** Common rational separators had strictly alternating signs at all eight vertices. Rank-specific polynomial sign certificates covered the large-\(q\) tails through rank 40; exact integer evaluations covered all **13,094** remaining rank/field-size pairs. Another 1,392 realizable polynomials passed multiplicity-aware Sturm counts. For \(r\ge41,\ q\ge r^3\), the scaled projective-gamma estimate bounded the error at the path-polynomial separators by \(32640053151313/37364319959706<1\), preserving every separating sign. Eighteen individual field sizes also passed through rank 64.

This rules out the proposed mechanism throughout those ranges. The remaining range \(r\ge41,\ q<r^3\) is not fully covered; the computation supports Conjecture 7.3 but does not prove it.
