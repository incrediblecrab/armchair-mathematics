REPORT:

**Unequal class growth cannot produce a counterexample in this family.** For every integer tuple \((n_1,n_2,n_3,n_4)\) with all \(n_i\ge4\), the rank-nine transversal cycle has **eight distinct negative dual Chow zeros**. This rules out the hypothesis, not a counterexample among other matroids.

I computed the gamma quartic \(G_{\mathbf n}\) on \(\{4,5,6,7\}^4\) by exact inversion of the reduced sign-twisted reverse characteristic kernel. Hall ranks and one-element extension tests gave 264 flat types and 6,766 strict comparable type pairs. For each fixed upper flat, the multiplicity of a lower type was \(\prod_i\binom{t_i}{u_i}\), using actual class counts. Rotation and reflection reduced the 256 grid tuples to 55 inversions.

Mixed finite differences gave the expansion
\[
G_{\mathbf n}(z)=\sum_{\mathbf a\in\{0,1,2,3\}^4}
Q_{\mathbf a}(z)\prod_{i=1}^4\binom{n_i-4}{a_i}.
\]
It is exact beyond the grid: four elements saturate a class’s four slots, so a flat either contains the whole class or at most three of its elements. In a flag, choosing the largest partial subset of size \(k\) contributes \(\binom{n_i}{k}\); all earlier nested choices are independent of \(n_i\). Thus flag counts, and hence the gamma coefficients by Theorem 4.9, have degree at most three in each size.

**Exact sign certificate.** Of the 256 mixed polynomials, 63 vanished. Across the other 193, the componentwise minima of
\[
\bigl(Q(0),\;-16^4Q(-1/16),\;3^4Q(-1/3),\;-Q(-1),\;[z^4]Q\bigr)
\]
were **\((1,106679,4874,3044,1385)\)**, all attained by \(Q_{(1,2,2,3)}=1+247z+3771z^2+7954z^3+1385z^4\).

The binomial weights are nonnegative, and \(Q_{(0,0,0,0)}\) is nonzero with weight one. Thus every \(G_{\mathbf n}\) has a root in each of \((-\infty,-1),\,(-1,-1/3),\,(-1/3,-1/16),\,(-1/16,0)\). These exhaust the quartic. Under \(H^*(x)=(1+x)^8G_{\mathbf n}(x/(1+x)^2)\), each root \(z<0\) gives two distinct negative reciprocal roots of \(x^2+(2-1/z)x+1=0\).
