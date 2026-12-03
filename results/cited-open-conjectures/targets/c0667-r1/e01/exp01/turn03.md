REPORT:

**No counterexample: all 304,052 admissible redistributions at orders \(21\le n\le199\) have a strictly larger gap than a same-order balanced double comet.** This covers every \(k\ge2\) and \(1\le j<k\) with \(n-2k\ge4\), not just the initial search window.

In the initial window, exact Sturm isolation compared 867 candidates against all 406 same-order comet parameters. The closest candidate was \((n,k,j)=(21,4,3)\): start with \(P_{13}\), attach one leaf to each endpoint and three to each next vertex inward. Its gap was between **2.250943 and 2.250944 times** the gap of the best comet, \(C(5,11)\). The exact gap enclosures were
\[
2^{68}g(T)\in[912391763982092260,912391763982092262],\qquad
2^{68}g(C(5,11))\in[405337461444204897,405337461444204899].
\]

For the full range, one smaller comet sufficed to reject each candidate. At each order I chose \(h\) maximizing \(M_n=(h-1)^{n-2h-2}\) over admissible \(h\ge3\). Theorem 3.1 gives \(g(C(h,n-2h))\le1/\sqrt{M_n}\). For every candidate, exact rational sign checks on the two reflection factors of the path determinant certified points \(x_-<x_+\) with
\[
\lambda_2(T)<x_-<x_+<\lambda_1(T),\qquad x_+-x_->1/\sqrt{M_n}.
\]
There were no inconclusive cases. The redistribution hypothesis is therefore ruled out throughout the paper’s unresolved range; the computation does not settle the conjecture for other trees.
