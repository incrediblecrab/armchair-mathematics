REPORT:

**\(C(5,11)\) is the unique minimizer up to isomorphism at \(n=21\).** The exhaustive search ruled out every noncomet, asymmetric or otherwise. This settles the hypothesis at order 21, not the conjecture at other orders.

Exact Sturm counts gave
\[
1509999712 < 2^{40}g(C(5,11)) < 1509999714.
\]
The runner-up was \(C(4,13)\), with \(1548190327 < 2^{40}g(C(4,13)) < 1548190329\). Every other tree had gap strictly greater than \(1/512\).

The enumeration covered all **2,144,505** isomorphism classes: each order-21 tree has a unique centroid, and its branches form an unordered multiset of rooted trees of sizes at most 10 totaling 20. The ten comet parameters give nine distinct trees because \(C(0,21)=C(1,19)\) up to isomorphism. For **each of the 2,144,496 noncomets**, exact tree inertia found an odd integer \(a\) with exactly one adjacency eigenvalue above \(a/8192\) and exactly one above \((a+16)/8192\), counting multiplicity. Thus \(\lambda_2\le a/8192\) and \(\lambda_1>(a+16)/8192\), certifying \(g>1/512\) with no unresolved cases.
