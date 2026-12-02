REPORT:

**The order-20 collision hypothesis is false.** All 823,065 unlabeled trees on 20 vertices had distinct canonical centroid encodings and distinct stable principal specializations.

Modulo \(998244353\), the rooted coloring recurrence at \(q=3\) gave 822,734 distinct residues: 822,403 singleton buckets and 331 buckets of size two. Evaluation at \(q=9\) separated all 331 tied pairs. The product of their squared residue differences was \(161321621\) modulo \(998244353\), so none was zero.

This is exact separation, not a probabilistic inference: the common denominator \(D_{20}(q)=\prod_{k=1}^{20}(1-q^k)\) was nonzero at both points, with residues \(559837140\) at \(q=3\) and \(538445291\) at \(q=9\). Equal rational functions would therefore agree at both points. No pair required a degree-190 numerator comparison.

Together with the reported checks through order 19 and the pole order at \(q=1\), this means any counterexample to Conjecture 2.11 must consist of two trees of the same order, **at least 21**. The unrestricted conjecture remains open.
