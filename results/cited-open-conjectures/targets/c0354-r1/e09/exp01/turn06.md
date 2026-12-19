REPORT:

No counterexample exists in either proposed block-orbit search. At \((61,12,12)\), the **exact maximum within both classes** is
\[
|H|=527{,}349{,}291{,}743{,}569,\qquad
|\mathcal F|=2|H|=1{,}054{,}698{,}583{,}487{,}138.
\]
Thus the best possible gain over the product is **zero**, even after exposing cuts 28 through 32. This rules out the hypothesis, not a counterexample outside these classes.

**Benchmark.** Scanning all 38 product splits using Katona’s theorem gives the maximum only at \(30+31\) and \(31+30\); the next distinct size is \(1{,}031{,}037{,}254{,}827{,}598\). The attaining family is the stated \(H_0\), with point 61 free: \(|H_0|=(\sum_{j=0}^9\binom{30}{j})^2=22{,}964{,}087^2\). Its exact ordered-pair minima on \([60]\) are **12 common ones, 12 common omissions, and 12 for each directed difference** \(|A\setminus r(B)|\).

**Upper-bound certificate.** After symmetry reduction, I covered every surviving section-zero orbit to its full binomial weight by groups of mutually conflicting orbits. A feasible \(H\) can use at most one orbit from each group, so the total group weight bounds \(|H|\).

| Blocks on \([60]\) | Product orbits | Outsider orbits | Weighted groups | Within-group pairs rechecked | Uncovered weight | Total group weight |
|---|---:|---:|---:|---:|---:|---:|
| \(24,5,1,1,5,24\) | 7,056 | 2,636 | 9,685 | 10,734 | 0 | 527,349,291,743,569 |
| \(24,4,1,1,1,1,4,24\) | 19,600 | 7,787 | 27,344 | 42,514 | 0 | 527,349,291,743,569 |

To reproduce the reduction, insert 61 between positions 30 and 31 and work with the full reversed-complement-invariant family. In each equal-size block pair, move a profile with more right ones than left ones to its swapped profile if the latter is absent. This preserves weight and feasibility: aligning two count pairs increases their minimum intersection; if an unsorted profile remains, its sorted mate was already available for comparison. Compress each triple \((i,61,r(i))\) of singleton positions leftward within each rank. Each triple rank is a chain, so this is ordinary shifting and commutes with reversed complementation. Iterate to stability. Only sorted outer 24-block counts can remain: otherwise pairing the unsorted profile with the reversed complement of its sorted mate permits zero outer intersection and at most six common middle points.

For the cover, use the forced descendants under those triple shifts and the inner block-pair sort. Two profiles conflict if some descendant pair, allowing the second profile also to be reversed-complemented, has fewer than 12 common ones or omissions. For full count vectors \(a,b\) and block sizes \(d\), the exact minima are \(\sum_i(a_i+b_i-d_i)_+\) and \(61-|a|-|b|+\sum_i(a_i+b_i-d_i)_+\). Apply the same test to self-pairs before building groups.

Order product anchors by increasing total conflicting outsider weight. Order outsiders by increasing conflicting anchor weight, then anchor count, then decreasing own weight. Break ties by lexicographic ID \((x,y,l,b,r)\): outer one-counts, inner left count, singleton mask with leftmost bit least significant, inner right count. For each anchor, greedily append positive-residual outsiders conflicting with every group member; subtract the minimum member residual and repeat until the anchor is exhausted. **Both covers exhausted every outsider demand at exactly the product weight.**
