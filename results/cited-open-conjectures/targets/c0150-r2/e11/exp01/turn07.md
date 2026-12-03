REPORT:

**No two nonisomorphic 29-vertex trees have the same stable principal specialization.** The exhaustive search covered all **5,469,566,585** isomorphism classes across 3,345 centroid limb-size profiles. Every 29-vertex tree has a unique centroid, so its unordered multiset of rooted limbs identifies its class without duplication.

Modulo \(998244353\), the common denominator satisfied \((D_{29}(3),D_{29}(9))=(470743131,722709936)\), so unequal residues certify unequal specializations. Exactly **14,984,379,456** unordered pairs tied at \(q=3\); only **21** also tied at \(q=9\).

All 21 were separated by exact coloring counts. Their first differing weights were **10** for 4 pairs, **11** for 8, **12** for 6, **13** for 2, and **14** for 1. At weight \(w\), counting proper colorings with colors \(0,\ldots,w\) gives the exact stable coefficient: no larger color can occur.

The last pair to separate had tree IDs `276621567708081920` and `264719353782164096`. To rebuild either tree, read its binary expansion from left to right: `1` opens a vertex as a child of the current vertex (the first opens the root), and `0` closes it. Both trees had residue vector \((358689279,74744397)\) and agreed through weight 13, but their coefficients of \(q^{14}\) were **26** and **18**, respectively.

Together with the reported searches through order 28 and the fact that different orders cannot collide, this puts any counterexample at **30 or more vertices**. It supports Conjecture 2.11 without proving it in general.
