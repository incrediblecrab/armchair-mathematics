REPORT:

**No bucket remains open.** For every rooted limb of order \(h\le99\) whose double through a new center is not a comet, the doubled tree has gap **strictly greater** than \(G_{2h+1}\). The paper’s theorem covers \(h\ge100\), so this settles the proposed hypothesis for all limb orders, not the conjecture for arbitrary trees.

Of 161,602 positive-\(s\) parameter buckets, 178 survived the two-edge bound and 164 survived after retaining a third edge only where needed. None survived at \(h\ge18\); all three initial survivors at \(h=17\) fell to the third-edge bound. At \(h=15\), the remaining \((d,s)\) were \((7,7),(8,4),(8,5),(8,6)\); at \(h=16\), only \((9,6)\) remained. Exact enumeration through \(h=16\) settled all residual cases: **376,343 non-comet rooted types, all strict losses**, among 376,464 rooted types. The \(s=0\) limbs double to comets.

| Limb order \(h\) | Non-comet rooted types | Winning comet | Exact enclosure of minimum non-comet gap divided by \(G_{2h+1}\) |
|---:|---:|---|---|
| 15 | 87,797 | \(C(6,19)\) | \((3.909608,\,3.909609)\) |
| 16 | 235,366 | \(C(6,21)\) | \((3.790255,\,3.790256)\) |

An explicit near miss at \(n=33\): take an eight-edge path from the root to a hub, attach five leaves and one two-edge arm to the hub, then double through a new center at the roots. Center deletion and interlacing give \(\lambda_2=\rho(H)\); folding gives \(\lambda_1\) as the largest root of \(xP_H-2P_{H-a}\). Exact dyadic positive-definiteness tests give
\[
750437297<2^{50}g(T)<750437299,\qquad
197991233<2^{50}G_{33}<197991235.
\]
Thus even this near miss loses by a factor above \(3.79\).

For the bucket certificates, after relocation it sufficed to test the retained vertices as leaves at one non-hub host: moving their components to the host with largest Perron entry cannot lower the radius, and at \(x\ge2\) a retained component of order \(j\le3\) has root resolvent at most \(j/x\). The resulting radius upper bounds and same-order comet gap upper bounds were dyadic; the strict bucket inequality was decided in integer arithmetic.
