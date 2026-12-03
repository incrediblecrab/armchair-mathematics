REPORT:

**No counterexample in the three-zone threshold family.** Across all 152,744 parameter tuples, every coloring contained a blue ordered \(\mathrm{AP}_\ell\). In each case, the minimum longest blue alternating path had exactly \(\ell\) vertices. Unequal end offsets tied the best constant offset but never improved on it.

| \((k,\ell,N)\) | Tuples tested | Minimum longest blue AP | Tuples attaining minimum | Example minimizing tuple | Blue \(\mathrm{AP}_\ell\) copies in example |
|---|---:|---:|---:|---|---:|
| \((4,7,21)\) | 25,088 | 7 | 253 | \((1,1,7,7,1)\) | 15 |
| \((5,8,32)\) | 46,656 | 8 | 361 | \((1,1,8,8,1)\) | 25 |
| \((6,9,44)\) | 81,000 | 9 | 952 | \((1,1,8,9,1)\) | 35 |

Tuples list the prefix and suffix lengths, then the prefix, middle, and suffix offsets. The blue interval DP used the paper’s left-start orientation. An independent embedding count confirmed the displayed copy counts and found zero blue \(\mathrm{AP}_{\ell+1}\) copies in each example. For **every** tuple, the increasing red adjacency matrix \(A\) and its Boolean power \(A^{k-1}\) had disjoint supports: no red edge closed an increasing red path of exactly \(k-1\) edges.

This rules out the proposed family at all three targets, not counterexamples among other colorings. Conjecture 4.13 remains unresolved.
