REPORT:

**\(R_{\mathrm{ord}}(\mathrm{MC}_5,\mathrm{AP}_6)=23\).** The search ruled out every possible maximum red increasing-path rank \(h\) on 23 vertices. Thus \((5,6)\) is not a counterexample: the conjectured value \(\lceil(5-\tfrac12)(6-1)\rceil=23\) is correct at this pair. The general conjecture remains open.

| Maximum rank \(h\) | Why an avoiding colouring on 23 vertices is impossible |
|---|---|
| \(1\)–\(5\) | Each rank is a blue clique of size at most five, so four ranks cover at most 20 vertices. The prior checked UNSAT proofs exclude all 15 size profiles for five ranks. |
| \(6\) | For a canonically chosen longest path, 16 certified interval bounds left 365 grouped gap profiles. Another 83 certified exclusions covered all 365. The 99 proofs used 282,780 reverse-unit-propagation additions. |
| \(7\) | Nine certified exclusions covered all 75 surviving grouped gap profiles, using 30,257 proof additions. |
| \(8\), \(9\) | Splitting the gaps of a longest path into two groups bounded the number of off-path vertices by \(6+8=14\) and \(6+7=13\), respectively. Both give at most 22 vertices. |
| \(10\) | Retaining a longest path and any five other vertices would give a 15-vertex avoiding colouring of exact height 10. That instance was certified UNSAT. |
| \(11\)–\(23\) | Eleven consecutive vertices along a red increasing path already force a target. The 934-clause instance was certified UNSAT in 13 proof additions. |

The gap exclusions are exhaustive because deleting vertices outside a marked longest path preserves its length and cannot create either forbidden graph. A certified impossible gap profile therefore also excludes every profile with at least as many vertices in each corresponding group. No solver timeout was counted as an exclusion.

**Matching lower certificate:** On 22 vertices, index edges \(i<j\) lexicographically from bit 0, with 1 meaning red. The mask `0x154e3c507c7f0fc1fe1ff8ff83ff87ff82fffd7ffefffa0bfff1fff40` has **0 red cycles among 26,334 five-tuples** and **0 blue alternating paths among 74,613 six-tuples**, using traversal \(a,f,b,e,c,d\) for \(a<b<c<d<e<f\).
