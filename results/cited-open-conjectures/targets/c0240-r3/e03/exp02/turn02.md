REPORT:

**All six instances have exact restricted maximum \(81\), well below the \(257\) needed for a counterexample.** The four-fibre hypothesis fails for the specified parameters: allowing all ten local pairs gives no gain over using one fixed translate.

I enumerated all \(6^4=1{,}296\) holes per instance and grouped identical covering-shift masks by multiplicity. Choose a selected mask \(c\) with the fewest shifts. Every other selected mask must intersect \(c\) and have at least \(|c|\) shifts. Even before checking compatibility among those other masks, the largest remaining pool, counting multiplicities, was:

| \(e\) | \((u,v)=(0,0)\) | \((0,1)\) | \((1,3)\) |
|---|---:|---:|---:|
| \((1,1,2,2)\) | 120 | 104 | 124 |
| \((1,2,1,2)\) | 81 | 116 | 110 |

For the sharp upper bound, I partitioned each pool into classes of pairwise disjoint masks. A compatible family can use at most one mask per class, so the sum of the largest multiplicity in each class is an upper bound. The partition used first fit in order of decreasing multiplicity, then decreasing mask size, then increasing integer mask (bit \(t\) denotes shift \(t\) in \(\mathbb Z_{20}\)). The largest bound over anchors was **81 in every instance**; no symmetry of the selected family was assumed.

The matching lower certificate is explicit: take every admissible hole contained in \(D\). Each fibre gives three choices—empty or either endpoint—so there are \(3^4=81\) holes, and shift zero covers every pair. This settles the restricted search, not the unrestricted conjecture.
