REPORT:
**No six-weight counterexample exists for any of the 64 integers \(8193\le n\le8256\).** The search exhausted asymmetric as well as reflection-invariant supports. This rules out the hypothesis on the stated range, not counterexamples with other support sizes.

The prime bound \(\deg q_F\ge p-1\) ruled out 25 rows outright. For the other 39, reflection gave 160,279 possible anchors \(a\), with all six weights in \([a,n-a]\). Among six eligible primes, at least one leaves \(a\) unmatched: the six possible partners \(a+p\) are distinct, but only five other weights are selected. For an unmatched anchor, Vandermonde invertibility requires at least five visible residue classes. This excluded 36,298 prime branches immediately.

The remaining 125,039 prime branches produced just **five five-site and five six-site modular matches**. For every five-site match, the exact partial moments had \(S_0\ne0\) and \(S_1/S_0\notin\mathbb Z\), so no sixth weight could complete it. Every six-site match failed at least one exact integer moment \(M_j=\sum_{k\in S}(-1)^k\binom nk k^j\), \(0\le j\le3\).

For the 152 anchors without a guaranteed unmatched prime, the whole-interval search covered **1,149,668** anchored six-subsets. Exactly 1,356 had \(M_0=0\); none had all four moments zero. By Lemma 3.1, every six-weight profile in the tested range therefore has deficit at most three.
