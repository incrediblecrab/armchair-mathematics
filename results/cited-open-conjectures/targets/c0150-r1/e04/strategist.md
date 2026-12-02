[
  {
    "idea": "Two leaf extensions on 20 vertices may collide even when their 19-vertex parents have different stable specializations.",
    "why": "Adding a leaf at v gives S_new = S_H/(1−q) − L(z B_{H,v}(z)), where S_H = ps(X_H) and L(z^j) = 1/(1−q^j). The subtraction removes exactly the colorings in which the leaf copies v. Differences between parents can therefore cancel differences between attachment sites; searching only within a parent would miss this.",
    "compute": "Extend each of the 317,955 order-19 trees at one vertex per automorphism orbit. Deduplicate by canonical unrooted code, but pool residues across all parents. Use the leaf formula at q=3 modulo 998244353, then q=243 on ties. There are at most 6,041,145 extensions before deduplication.",
    "progress_signal": "Exactly 823,065 distinct codes verifies coverage. If every pair separates, order 20 is excluded. For any surviving pair, output both edge lists and compare D_20 S over the integers, where D_n = ∏_{j=1}^n(1−q^j); coefficients through degree 190 suffice."
  },
  {
    "idea": "Uniformly subdivide two different cores that have the same counts of two-color assignments on their original vertices.",
    "why": "For a core H, tabulate every subset A by (|A|, e(A), e(V−A)), where e counts induced edges. If A has color a and its complement color b, these three numbers determine the contribution after summing over unrestricted colors inside every replacement path: each path has endpoint type aa, bb, or ab. Equal tables thus match the entire sector using at most two core colors for every subdivision length, not just for a finite palette.",
    "compute": "For each core order m=10 through 15, enumerate free trees and build the tables by a Gray-code subset scan. Within equal-table buckets, replace each edge by a path of L=2, 3, or 4 edges. For each fixed (m,L) with n=1+L(m−1)≥20, compare the full stable values at q=3 and 243 modulo 998244353.",
    "progress_signal": "Count nonisomorphic equal-table pairs first; an empty bucket needs no subdivision work. For a pair that separates, the discrepancy must come from at least three core colors. A surviving pair requires explicit cores, L, distinct unrooted codes, and equal integer numerators D_n S."
  },
  {
    "idea": "Arrange rooted three-vertex paths along a chain according to different binary de Bruijn words, so short runs of joining-edge constraints cancel exactly.",
    "why": "Use 0 for a path rooted at its middle and 1 for the same path rooted at an end. In inclusion–exclusion on the joining edges, a run of j forced equalities depends only on its j+1 blocks. Counts of disjoint runs follow by subtracting overlapping placements; a connected overlap of runs with j total edges spans at most j+1 blocks. Thus matching all window counts through length k matches every layer with fewer than k forced equalities, with all internal block colorings already summed.",
    "compute": "For k=4 and 5, take each binary de Bruijn cycle of order k, start at its unique window of k zeros, and append its first k−1 bits to linearize it. This gives 16 and 2,048 words respectively, with matching short-window counts and fixed ends. Join consecutive block roots by an edge, deduplicate unrooted codes, and compare full stable values at q=3 and 243 modulo 998244353.",
    "progress_signal": "Mark forced joining-edge equalities by y and count pairs still tied at the first unforced layer, y^k. Test the full value at y=1 regardless: unequal individual layers could cancel. For a full tie, the two words specify the trees; certify nonisomorphism and compare D_n S through degree 1,596 for n=57 or 5,778 for n=108."
  }
]
