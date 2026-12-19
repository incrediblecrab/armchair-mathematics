REPORT:

**No counterexample.** The edge hypothesis holds for every tree, and the equality-aware exact computation gives \(g_n=G_n\) for every \(21\le n\le49\). At each tested order the minimizer is unique up to isomorphism: it is \(C(k,n-2k)\) with \(k=5,6,7,8\) on orders \(21\!-\!27,\ 28\!-\!34,\ 35\!-\!41,\ 42\!-\!49\), respectively.

The edge hypothesis follows directly from interlacing: \(\rho(T-v)\ge\lambda_2(T)\) for every vertex \(v\). Point \(v\) toward a component attaining \(\rho(T-v)\). Following arrows must give a two-cycle, and the two selected components are exactly the limbs of that edge. **Equality is necessary:** in each odd-order winning comet, deleting the middle vertex gives two identical branches. Interlacing pins \(\lambda_2\) to their common radius, which is also the smaller limb radius of a middle-edge cut.

For the computation, I used a certified dyadic \(U>G_n\) and set \(x=\min(r_1,r_2)+U\). If \(\max(r_1,r_2)\ge x\), or if \(x\) exceeds both radii and the product of the two attachment resolvents at \(x\) is at least one, then \(\lambda_1(T)\ge x\). On a witnessing edge this gives \(g(T)\ge U>G_n\), without assuming strict interlacing.

Only orders 21 and 22 had surviving buckets with a vertex off the root-to-maximum path that was not adjacent to the maximum. Exact enumeration resolved them all:

| Order | Distinct rooted pairs | Limb radius \(\le2\) | Radius separation | Resolvent rejection | Left |
|---:|---:|---:|---:|---:|---:|
| 21 | 1,607 | 152 | 1,431 | 24 | 0 |
| 22 | 11,486 | 374 | 10,778 | 334 | 0 |

Across all 29 orders, **43 broom-pair cuts** reached ranked root isolation. All were balanced comets: 29 winning cuts and 14 strict losses. No non-comet survived. This settles the tested orders, not the full conjecture; arbitrary trees at orders \(50\!-\!199\) remain unresolved by this computation.
