REPORT:

**No counterexample exists in the specified two-layer family.** For all six parameter pairs, every mask triple strictly below the conjectured edge count has a missing edge \(xy\) whose common neighborhood contains no \(K_s\). This rules out saturation: every edge of \(K_s\vee P_4\) lies in a \(K_{s+2}\), so a copy created by adding \(xy\) would require an existing \(K_s\) in \(N(x)\cap N(y)\).

| \(s\) | \(n\) | Conjectured count | Below budget: some missing pair has \(<s\) common neighbors | Below budget: remaining triples failing the clique test | Minimum saturated edges in family | Attaining masks \((A,B,C)\) |
|---:|---:|---:|---:|---:|---:|:---|
| 5 | 18 | 83 | 89,797 | 49 | 117 | (11, 13, 127) |
| 5 | 20 | 94 | 475,668 | 0 | 130 | (27, 27, 231) |
| 5 | 22 | 105 | 695,860 | 0 | 165 | (13, 23, 255) |
| 7 | 18 | 105 | 119,842 | 1,828 | 135 | (15, 15, 127) |
| 7 | 20 | 120 | 889,600 | 2,432 | 155 | (15, 23, 255) |
| 7 | 22 | 135 | 1,691,526 | 3,696 | 187 | (27, 29, 511) |

The two failure columns are disjoint and count mask triples **before** symmetry reduction. To rebuild each minimizer, take \(h=n/2\). In layer 0 or 1, bit \(d-1\) of \(A\) or \(B\) selects undirected cyclic distance \(d\), respectively. Bit \(j\) of \(C\) selects all edges \((0,i)(1,i+j\bmod h)\).

I searched in increasing edge count. For triples passing the clique test, I rejected any base graph with an ordinary \(P_4\) in the common neighborhood of an \(s\)-clique. I then added **one edge** from each missing-edge translation orbit in turn and repeated the copy test. The restricted minima exceed the conjectured counts by 30–60 edges. The proposed family is therefore ruled out for these parameters; this does not settle the conjecture for unrestricted graphs.
