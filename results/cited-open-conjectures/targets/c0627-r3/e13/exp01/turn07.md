REPORT:

**The five-packet hypothesis holds for the entire \(13\)-singleton, \(11\)-double cap profile in \(C_3^7\).** Every such 35-term sequence has \(N_{21}^0\ge1\). This rules out the profile as a source of counterexamples; it does not settle Conjecture 1.1.

The exact test was as follows. Let \(g\) be the sum of the 24 distinct sites, each counted once. For a matching of five pairs of doubled sites, let \(H\) span the five independent differences and let \(d\) be the spare doubled site. If the omissions are \(e\) copies of \(d\) and a set \(T\) of \(4-e\) singles, the matching succeeds exactly when
\[
\sigma(T)-g\in (1-e)d+H.
\]
Indeed, the five packets supply ten terms and can correct by any element of \(H\); the unomitted remainder supplies eleven terms. Thus a successful test certifies an actual 21-term zero sum.

| Affine rank of doubles | Exhaustive result |
|---|---|
| 7 | Across 108 spanning ten-site cap classes and 230,300 legal eleventh-site extensions of their representatives, the union of the matching spaces \(H\) missed **at most 14** vectors. The 13 singles have **at least 18** distinct triple sums: they contain an affine four-frame, and adjoining a sixth site gives 18, 19, or 20 triple sums. Hence \(e=1\) succeeds. |
| 6 | Translate the doubles into their span \(W\). Across 56 spanning nine-site cap classes and 12,936,865 legal unordered extension pairs, the union of \(d+H\) missed **at most two** vectors of \(W\). For all 105 singleton multiplicity profiles in \(C_3^7/W\), at least **five** distinct four-sums lie in \(g+W\). Hence \(e=0\) succeeds. |
| 5 | Here \(H=W\). Over all 203,490 projected singleton profiles in \(C_3^2\), the exact indexed four-omission count at the required target ranged from **1 to 1,365**. The minimum occurred for 72 profiles; none failed. |
| \(h\le4\) | The disjoint-pair wedge repair has determinant \(2\bmod 3\), giving \(h\) independent packets. A maximal projected zero-sum subsequence of singles leaves at most \(2(7-h)\) unused. In every resulting length case, the remaining doubles suffice to pad to \(21-2h\), and the packets correct the sum. |

A hole for **one** matching was not rare: the initial enumeration found 35,496 labelled pairs of a length-15 quotient profile and a missing four-sum target. What ruled out a counterexample was testing the **same singles against alternative matchings**. No threshold-length sequence survived that test.
