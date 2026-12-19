REPORT:
**No two nonisomorphic 21-vertex trees have the same stable principal specialization.** The exhaustive computation produced 2,144,505 distinct canonical encodings, one per unlabeled tree: each tree has a unique centroid, and its rooted limbs form a multiset of total order 20 with each limb of order at most 10.

I evaluated \(S_T=\operatorname{ps}(X_T)\) by the rooted recurrence modulo \(p=998244353\). Both evaluations were defined: the common denominator \(D_{21}(q)=\prod_{j=1}^{21}(1-q^j)\) had residues \(788424281\) at \(q=3\) and \(441021056\) at \(q=9\).

At \(q=3\), the 2,142,219 residue buckets comprised 2,139,934 singletons, 2,284 pairs, and one triple. Among the resulting 2,287 tied unordered pairs, the product of all squared differences \((S_T(9)-S_{T'}(9))^2\) was **63,419,530 modulo \(p\)**. This nonzero product certifies that every tie split at \(q=9\). No pair required a degree-210 numerator comparison.

The order-21 hypothesis is therefore ruled out exactly. Together with the reported exclusions through order 20 and recoverability of tree order, any counterexample to Conjecture 2.11 must have **at least 22 vertices in each tree**. The general conjecture remains open.
