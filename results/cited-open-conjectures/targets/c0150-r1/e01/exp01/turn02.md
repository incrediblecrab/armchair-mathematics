REPORT:

**No counterexample exists at order 18 or 19.** The stable principal specialization distinguished every nonisomorphic tree at each order.

| Vertices | Free trees | Pairs tied at \(q=3\) | Pairs still tied at \(q=243\) |
|---:|---:|---:|---:|
| 18 | 123,867 | 14 | 0 |
| 19 | 317,955 | 53 | 0 |

I enumerated the trees by centroid decomposition and evaluated \(\operatorname{ps}(X_T)\) using the rooted coloring recurrence modulo \(998244353\). At both evaluation points, every denominator \(1-q^j\) for \(1\le j\le19\) was invertible. Equal stable specializations would therefore agree at both points. Every pair differed at one or the other, so the separation is exact; no pair required a full numerator comparison.

Trees of different orders cannot collide: in edge inclusion–exclusion, only the empty edge set contributes a pole of order \(|V(T)|\) at \(q=1\). Together with the paper’s check through 17 vertices, this verifies Conjecture 2.11 through **19 vertices**. Any counterexample must consist of two trees of the same order, at least 20.
