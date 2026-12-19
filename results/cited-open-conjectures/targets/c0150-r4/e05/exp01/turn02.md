REPORT:

**No two nonisomorphic 21-vertex trees have the same stable principal specialization.** The enumeration covered all 2,144,505 isomorphism classes exactly once: each tree has a unique centroid, and its rooted branches form an unordered multiset of total size 20 with each branch of size at most 10.

I evaluated \(P_T=\operatorname{ps}(X_T)\) modulo \(998244353\) using the rooted coloring recurrence. At \(q=3\), there were **2,142,219 distinct residues**: 2,139,934 singleton buckets, 2,284 doubletons, and one tripleton. This left 2,287 unordered pairs to check at \(q=9\).

Over those 2,287 pairs, the product of \((P_T(9)-P_{T'}(9))^2\) was **63,419,530 modulo 998,244,353**, so every pair separated. Both evaluations were valid: the common denominator \(D_{21}\) had residues 788,424,281 at \(3\) and 441,021,056 at \(9\). Thus the order-21 counterexample hypothesis is ruled out exactly; Conjecture 2.11 remains open in general.
