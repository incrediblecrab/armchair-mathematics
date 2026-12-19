REPORT:
**No two nonisomorphic 24-vertex trees have equal stable principal specializations.** The exhaustive search pooled 27,940,136 unique-centroid trees and 11,359,761 trees formed from unordered pairs of rooted 12-vertex halves, including equal halves. This covers all 39,299,897 isomorphism classes.

Modulo \(p=998244353\), the common denominator \(D_{24}(q)=\prod_{j=1}^{24}(1-q^j)\) had residues \(D_{24}(3)=87903927\) and \(D_{24}(9)=516243532\). Both are nonzero, so a difference at either evaluation proves the stable specializations unequal.

At \(q=3\), the numbers of buckets of sizes 1, 2, 3, and 4 were respectively 37,783,591, 743,333, 9,744, and 102. This left **773,177 tied unordered pairs**, including 317,632 across centroid classes. At \(q=9\), **zero pairs survived**: the product of \((S_T(9)-S_{T'}(9))^2\) over all 773,177 pairs was \(561461364\bmod p\). No pair required a degree-276 numerator comparison.

The order-24 counterexample hypothesis is ruled out. Combined with the reported checks through order 23 and the pole order at \(q=1\) recovering the vertex count, any counterexample must involve two trees of the same order, at least 25. Conjecture 2.11 remains open in general.
