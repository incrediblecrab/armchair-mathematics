REPORT:

**Neither proposed pattern gives a counterexample.** For every cyclic group size \(n\) and every parameter choice with the indicated holes distinct, the unrestricted maximum is exactly \(2^{|D|}\). Its density is therefore \(2^{-|B|}\). This rules out the hypothesis for both patterns, not for arbitrary \(B\).

| Holes \(D\) | Exact maximum \(\lvert\mathcal F\rvert\) | Realizable relation types | Symmetry orbits checked |
|---|---:|---:|---:|
| \(\{0,1,2,3,4,a\}\) | 64 | 274 | 142 |
| \(\{0,1,2,a,a+1,b,b+1\}\) | 128 | 25,957 | 6,585 |

At the requested starting point \((n,a,b)=(17,4,10)\), the **unrestricted optimum was 128; the three-seed optimum was only 30**. For the unrestricted upper bound, downward-close the omission family and translate it to contain \(\{0\}\). The resulting 782 candidate omissions had 148 distinct signatures \(T(X)=\{t:X\subseteq D+t\}\). Two omissions are compatible exactly when their signatures intersect. A clique using a one-element signature lies in a single translate and has size at most 128. For all remaining signatures, a coloring into 37 classes of pairwise disjoint signatures gave a weighted upper bound of just 49. All 128 subsets of \(D\) attain the unrestricted bound, giving density \(1/1024\).

The check covered **all \(n\)**, not just a sweep. After anchoring, the graph depends only on equalities among labels \(d_i-d_j-d_k\). Encoding the holes as linear forms in \((1,a,b)\) turns those equalities into modular relations. Beyond the computed minor bounds \(36\) and \(108\), rank-zero and rank-one types are exhausted by enumerating the possible orders of a primitive relation. Rank two can persist only for seven holes; Cramer’s rule reproduces each such type at \(109\le n'\le117\) by preserving \(n\) modulo a nonzero minor of absolute value at most 9. Every realizable type already had a representative by \(n=40\) and \(n=93\), respectively. Exact weighted-clique bounds settled all but one orbit; for that \(n=9\) orbit, the XOR cosets of \(\{0,63,455,504\}\) partitioned the 512 sets into 128 classes, with **zero compatible pairs** among the 768 distinct within-class pairs.
