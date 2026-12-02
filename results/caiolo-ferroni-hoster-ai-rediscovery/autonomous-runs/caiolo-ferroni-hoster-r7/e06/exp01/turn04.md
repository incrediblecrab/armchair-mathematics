REPORT:

**No counterexample: every feasible truncation in this family has \(r-1\) distinct negative Chow roots for \(3\le r\le10\), for all wheel sizes \(q\ge3\) and all \(a,b\ge1\).** This excludes arbitrarily large wheels and arbitrarily unbalanced part sizes, not just the sampled graphs. The construction is therefore unpromising through rank ten; higher ranks and Conjecture 7.3 in general remain open.

**Exact separator certificate.** Put \(d=r-1\), \(s=\lfloor d/2\rfloor\), and write \(H^*(x)=(1+x)^d\Gamma(x/(1+x)^2)\). All **9,353** nonzero coefficient polynomials \(Q\) in the shifted binomial expansions passed. For probes \(c_i=A_i/B_i\) in lowest terms, the last column gives the respective minima of \(Q(0)\), each \((-1)^iB_i^sQ(-c_i)\) starting at \(i=1\), and \([t^s]Q\).

| \(r\) | Nonzero \(Q\) | Probes \(c_i\) | Signed minima |
|---:|---:|---|---|
| 3 | 50 | none | 2, 2 |
| 4 | 126 | none | 4, 16 |
| 5 | 255 | \(1/4\) | 8, 184, 40 |
| 6 | 487 | \(1/8\) | 16, 1616, 688 |
| 7 | 875 | \(1/32,1/2\) | 32, 585632, 5728, 1952 |
| 8 | 1484 | \(1/64,1/4\) | 64, 10683008, 76672, 57984 |
| 9 | 2391 | \(1/64,1/8,1\) | 128, 4228352896, 7261312, 389632, 177280 |
| 10 | 3685 | \(1/128,1/8,1/2\) | 256, 146697681664, 50775296, 7005952, 8062208 |

**Why the certificate covers all parameters.** I counted flats as connected vertex partitions, grouping private vertices within each part. For each rank-\(j\) flat \(U\), I computed \(F^*_{\hat0U}\) recursively by Proposition 4.6. Eliminating the top term using Proposition 4.7 gives, with \([k]_x=1+\cdots+x^{k-1}\),
\[
H^*(x)=\sum_{j=0}^{r-1}(-1)^{r-j+1}[r-j]_x
\sum_{\operatorname{rk}U=j}F^*_{\hat0U}(x).
\]
Thus only proper flats are needed. Their nonsingleton blocks use at most \(d\) private vertices from each independent part, so the binomial degree in each of \(a,b\) is at most \(d\).

There is also a finite degree bound in the wheel size. Write \(n=q-2\) for the number of ordinary rim vertices on the path between the two rim terminals. A last proper flat uses at most \(2d\) vertices in nonsingleton blocks altogether. If its ordinary support uses \(t>0\) vertices in \(k\) runs and touches \(p\) path endpoints, then, for \(n\ge2d+1\), the number of placements with those run lengths and specified endpoint contacts is \(\binom{n-t-1}{k-p}\), by distributing the inactive vertices among the gaps. Every placement has the same induced graph on the support, hence the same flag contribution. Empty support is constant. This proves tail degree at most \(2d\) in \(n\), without extrapolating from observed differences.

For \(1\le n\le2d\), I took mixed differences in \(a,b\) at every positive anchor with \(a+b=\max(2,r-q)\). For the tail I took mixed differences in all three parameters at \((n,a,b)=(2d+1,1,1)\); the highest nonzero wheel difference was exactly \(d\) at every tested rank. These expansions cover the feasible region with nonnegative binomial weights. The strict signs therefore persist for \(\Gamma\), giving \(s\) distinct negative roots. Each yields two distinct negative reciprocal Chow roots, with one additional root at \(-1\) when \(d\) is odd.

**Independent check from the definitions.** For the strict truncation \((q,a,b,r)=(4,1,3,7)\), direct Möbius and sign-twisted reversed-kernel inversion on labelled flats gave
\[
H^*(x)=1257(1+x^6)+75954(x+x^5)+566217(x^2+x^4)+1055657x^3.
\]
Its square-free degree is six and its Sturm variations at \((-\infty,0,+\infty)\) are \((6,0,0)\). Swapping the two private part sizes changed the constant coefficient from \(1257\) to \(1361\), confirming that the attachment asymmetry affects the polynomial, but the same separators still work.
