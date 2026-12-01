REPORT:

**H3 is ruled out for all integer excesses \(s_1,s_2,s_3\ge1\), not just the grid.** For capacities \((2,3,5)\) and truncation ranks \(7,8,9\), the dual Chow polynomial has respectively \(6,7,8\) distinct negative zeros. This supports Conjecture 7.3 without settling it for other matroids.

**Exact grid result.** I counted subflats by products of binomial coefficients, treating a whole-block coordinate as one choice, and computed \(F^*\) and \(H^*\) by Propositions 4.6–4.7. In all 125 cases at each rank, \(\Gamma\) was square-free of full degree \(d=\lfloor(r-1)/2\rfloor\). Its Sturm variations at \((-\infty,0,+\infty)\) were \((d,0,0)\): zero deficit in all 375 tests.

**Certificate for arbitrary block sizes.** Put \(u_i=s_i-1\). In each flag, choosing the largest proper subset in block \(i\) leaves a number of nested choices independent of \(n_i\). Thus every flag count, and by Theorem 4.9 every coefficient of \(\Gamma_r\), has multidegree at most \((1,2,4)\). The 30 evaluations on \(0\le u_1\le1,\ 0\le u_2\le2,\ 0\le u_3\le4\) therefore give the exact expansion
\[
\Gamma_r(t;\mathbf u)=\sum_{\mathbf k}B_{\mathbf k}(t)\prod_{i=1}^3\binom{u_i}{k_i},
\qquad B_{\mathbf k}=(\Delta_1^{k_1}\Delta_2^{k_2}\Delta_3^{k_3}\Gamma_r)(t;\mathbf0).
\]
The following rational points separate the roots independently of all three block sizes. For the listed \(q_j=a_j/b_j\), the minima column gives, over nonzero \(B_{\mathbf k}\), the minimum constant coefficient, then the minima of \((-1)^j b_j^d B_{\mathbf k}(-q_j)\) in order starting at \(j=1\), then the minimum leading coefficient of degree \(d\).

| Rank | Nonzero \(B_{\mathbf k}\) | \(q_j\), in order | Exact minima |
|---|---:|---|---|
| 7 | 29 | \(1/5,\ 1\) | \(1,\ 211,\ 113,\ 61\) |
| 8 | 30 | \(1/9,\ 1/2\) | \(1,\ 987,\ 602,\ 906\) |
| 9 | 30 | \(1/16,\ 1/3,\ 1\) | \(2,\ 84705,\ 7144,\ 2816,\ 1276\) |

All minima are strictly positive. The binomial weights are nonnegative, and \(B_{\mathbf0}\ne0\) always has weight one. Hence \(\Gamma_r\) alternates sign from \(0\) through the listed negative points to \(-\infty\), forcing one simple root in each of \(d\) disjoint intervals. Each root lifts under \(t=x/(1+x)^2\) to two distinct negative reciprocal zeros of \(H^*\); rank 8 has the additional simple zero \(-1\).

**Requested symbolic slice.** For rank 7 and sizes \((18,4,5+s)\), put \(u=s-1\). The exact polynomial is
\[
24\Gamma(t)=(1,t,t^2,t^3)
\begin{pmatrix}
97920&66354&17209&2046&95\\
6410448&4251356&1066192&120376&5180\\
27993504&18249898&4478687&492158&20497\\
7860000&5053360&1220272&131660&5372
\end{pmatrix}
(1,u,u^2,u^3,u^4)^{\mathsf T}.
\]
The discriminant in \(t\) of \(24\Gamma\) has degree 16 in \(u\). All 17 coefficients are positive; the least is \(5{,}982{,}348{,}278{,}729{,}860\). The cubic leading coefficient is also strictly positive for \(u\ge0\), so there is neither a collision nor a degree drop anywhere on the slice.
