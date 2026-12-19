REPORT:

**No counterexample: the stretched bridge loses for every \(z\ge1\) with the specified head \(H\).** Stretching does improve on center padding, but even its closest approach has gap more than \(22\) times the minimum comet gap.

To rebuild the stretched tree \(T_z\), take a path of \(d=z+16\) edges and attach five leaves and two disjoint two-edge arms at each endpoint. Its order is \(n=z+35\). Exact gap certificates for the seed and the closest case are below. Each integer \(a\) in a gap column certifies \(a<2^{72}g<a+1\).

| Case | Unique best comet | \(2^{72}g(T_z)\), lower endpoint | \(2^{72}G_n\), lower endpoint | Certified \(g(T_z)/G_n\) |
|---|---|---:|---:|---:|
| Seed: \(z=2,\ n=37\) | \(C(7,23)\) | 625327971026450 | 25831870589141 | \((24.207614,24.207615)\) |
| Closest: \(z=6,\ n=41\) | \(C(7,27)\) | 15910365616129 | 717551960809 | \((22.173119,22.173120)\) |

For \(36\le n\le73\), exact rational isolation of the two largest roots and comparison against every same-order comet showed that the ratio decreases strictly through \(n=41\), then increases strictly through \(n=73\). For the stretch, the two roots are the zeros above \(2\) of
\[
x-\frac5x-\frac{2x}{x^2-1}-\frac{p_{d-2}(x)\pm1}{p_{d-1}(x)}.
\]
For the infinite tail, put \(q=19/48\) and \(u=q+q^{-1}\). The symmetric equation gives \(\lambda_1<u\); two disjoint induced \(K_{1,8}\)'s give \(\lambda_2\ge\sqrt8\). On this interval the antisymmetric Schur derivative is at most \(82028869/22924944<4\), giving \(g(T_z)>1/(2p_{d-1}(u))\). Comparing with \(C(8,n-16)\) then gives
\[
\left(\frac{g(T_z)}{G_n}\right)^2>
\left(\frac{7(1-q^2)}2\right)^2(7q^2)^{d-1}>900
\qquad(d\ge55,\ n\ge74).
\]
Thus \(n=41\) is the unique closest order over the entire family.

**Center padding cannot rescue this head.** At \(n=37\), the two-edge center branch has gap ratio in \((186.373452,186.373453)\); two center leaves give \((225.617896,225.617897)\). More generally, deleting the padded center pins \(\lambda_2=\rho(H)\) whenever every spare branch has radius at most \(\rho(H)\). Stretching instead gives \(\lambda_2\ge\rho(H)\) by interlacing and strictly lowers \(\lambda_1\), since the symmetric bridge response decreases with bridge length above \(2\). The stretch loss therefore excludes those paddings too, without settling the conjecture for other trees.
