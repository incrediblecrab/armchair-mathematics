REPORT:
**No two nonisomorphic 22-vertex trees have the same stable principal specialization.** The exhaustive search produced 5,623,756 distinct canonical encodings: 3,926,353 trees with one centroid and 1,697,403 with two. Both classes were compared in a single pool.

Write \(S_T=\operatorname{ps}(X_T)\). Modulo \(p=998244353\), the common denominator satisfied \(D_{22}(3)=377149755\) and \(D_{22}(9)=460747263\), so both evaluations were defined. At \(q=3\), there were 5,607,850 distinct residues: 5,591,983 singleton buckets, 15,829 doubles, 37 triples, and one quadruple. This left 15,946 tied unordered pairs, including 6,650 pairs crossing the two centroid classes.

Over all 15,946 tied pairs, the exact certificate was
\[
\prod_{\{T,T'\}:\,S_T(3)=S_{T'}(3)}
\bigl(S_T(9)-S_{T'}(9)\bigr)^2
\equiv 519930938\not\equiv0\pmod p.
\]
Thus every pair tied at \(q=3\) differed at \(q=9\). No candidate remained for polynomial comparison: unequal residues at a defined evaluation prove unequal rational functions. Together with the reported checks through order 21 and recoverability of tree order, this raises the minimum possible counterexample order to **23**. Conjecture 2.11 remains open.
