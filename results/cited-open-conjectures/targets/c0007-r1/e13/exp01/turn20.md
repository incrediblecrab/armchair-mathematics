REPORT:

No counterexample was certified. The result remains \(25\le R_{\mathrm{ord}}(K_5,\mathrm{AP}_6)\le26\), with conjectured value \(26\). A 25-vertex avoider would confirm this instance; excluding every such avoider would refute it. The computation did neither.

The two-clique test retained **4,241,576 of 412,876,800** marked interleaving–mask assignments. None had more than ten blue cross edges. Of 317 cross-edge types up to permutations within each side, 253 admitted an order, 45 contained a blue \(K_6\), and 19 had no admissible order despite containing no blue \(K_6\). Thus the order test adds a restriction that clique counting misses.

| Branch of the blue-edge-minimal search | Exact result |
|---|---|
| Minimum anchor sum \(s=26\), 90 blue edges | Excluded, conditional on the supplied anchor classification. For the two 18-vertex red neighbourhoods, the \((58,58)\) case had no compatible rooted order. All 18 cases with exactly one tight 58-edge neighbourhood had checked UNSAT proofs. All 24 \((59,59)\) cases returned UNSAT, without independent proof replay. |
| \(s=27,28\), two disjoint red-triangle-free 12-sets | Four candidate graphs at 89 edges and 23 at 90 survived criticality and the anchor-sum filter. None admitted a shared order; all 27 proofs replayed in 12,603 RUP additions. |
| \(s=27,28\), two degree-six anchors of a minimum red \(K_4\) with 12 common red neighbours | Excluded at both budgets. All 173 overlays with both neighbourhoods at 58–59 edges had checked contradictions. Of 141 higher-edge shape pairs, 28 failed the degree bound and the remaining 113 had checked contradictions. |
| Two such anchors with 11 common red neighbours spanning 29 blue edges | When both 18-vertex neighbourhoods had 58 blue edges, exactly one overlay survived. It had **no** minimal cross-edge set of size two or three blocking every red \(K_5\), as required at 89 or 90 edges respectively. Other neighbourhood budgets were not exhausted. |

**Assessment:** pinning cliques and requiring private red-\(K_5\) witnesses is promising for pruning, but it does not yet distinguish 25 from 26. In particular, the remaining \(s=27,28\) profiles need not contain the tested pair of degree-six anchors. No 25-vertex mask passed both defining tests.
