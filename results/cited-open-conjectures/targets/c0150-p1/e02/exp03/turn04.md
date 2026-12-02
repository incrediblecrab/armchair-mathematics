REPORT:

**No counterexample occurs in the prescribed family.** All 1,260 nonisomorphic trees were distinguished. Long subdivisions delayed the first unequal Taylor coefficient—one pair agreed through degree 29—but no pair had equal stable principal specializations. This excludes the tested construction, not a counterexample to Conjecture 2.11 elsewhere.

For each \(h,L\), I enumerated all three-edge choices and deduplicated by the canonical code of the edge-marked core. This is exact because suppressing the degree-two vertices recovers the core and its path lengths. The comparisons pooled all cores at each order. Triples in the table are ordered by \(L=3,5,7\).

| \(h\) | Cores | Raw choices per \(L\) | Nonisomorphic trees per \(L\) | Orders \(n\) | Distinct stable residues | Least Taylor degree separating every pair |
|---:|---:|---:|---:|---|---|---|
| 4 | 2 | 168 | 34 | 31, 49, 67 | 34, 34, 34 | 11, 17, 23 |
| 5 | 2 | 330 | 98 | 37, 59, 81 | 98, 98, 98 | 12, 18, 24 |
| 6 | 4 | 1,144 | 288 | 43, 69, 95 | 288, 288, 288 | 14, 22, 30 |

The stable residues evaluate \(F_T=\operatorname{ps}(X_T)\) at \(q=2\) modulo \(2^{127}-1\), using edge inclusion–exclusion with component factor \((-1)^{k-1}/(1-q^k)\) for a component of size \(k\). Every denominator is invertible since \(k\le95\), so unequal residues **prove** unequal rational functions. Different orders are already separated by the pole order at \(q=1\).

For the Taylor test, write \(t=q-1\) and \(G_T(t)=(-t)^nF_T(1+t)\). In **all nine** groups, the coefficients agreed through degree \(L+1\). Degree \(L+2\) split each group into exactly four classes according to how many of the three long edges joined two hubs. The table’s last column uses exact Taylor coefficients, not modular agreement.

**Closest pair.** Take hub edges \(01,02,03,14,15\), and attach leaf pairs \((6,7),(8,9),(10,11),(12,13)\) to hubs \(2,3,4,5\), respectively. In both trees give edges \((2,6),(2,7)\) length 8. Give the third length-8 path to \((3,8)\) in \(A\) and \((4,10)\) in \(B\); every other edge has length 7. These 95-vertex trees agree through degree 29, but their first difference is exactly
\[
[t^{30}](G_A-G_B)=
\frac{44810233755305010150728029810063187}
     {15195805832920801367156840202240000000}\ne0.
\]
