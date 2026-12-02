[
  {
    "idea": "Graft the same rooted tree at two inequivalent vertices whose deletion gives isomorphic forests.",
    "why": "Take three copies of a tree R with ordered vertices x≠y. Join them by paths y₁–u–x₂ and y₂–v–x₃ to form H. Deleting either u or v leaves one copy of R and the same two-copy chain. Thus the rooted messages B_{H,u} and B_{H,v} have equal coefficients of z, namely S_{H−u}=S_{H−v}, even when no automorphism exchanges u and v. A graft need only cancel the remaining message difference, not make the messages identical.",
    "compute": "Enumerate R on 5–9 vertices, all ordered port pairs, and all rooted grafts G on 1–5 vertices. Join the root of G by one edge to u or v; retain nonisomorphic outputs of order n≥20. With h_j=1/(1−q^j), the exact difference is −Σ_{j,k} [z^j](B_{H,u}−B_{H,v}) [z^k]B_G h_{j+k}. Test it at q=3 and 243 modulo 998244353.",
    "progress_signal": "Record which grafts, if any, annihilate a nonzero message difference at both points. For every survivor, including identical-message cases, output R, its ports, G, distinct unrooted codes, and compare the integer polynomials D_n S_T exactly."
  },
  {
    "idea": "Attach r leaves to every vertex of two adjacency-cospectral tree cores and test whether the resulting trees collide.",
    "why": "Cospectral trees have the same number of k-edge matchings for every k. Consequently, every contribution in which the retained core edges form a matching cancels between the two trees, even after summing over all choices of pendant edges. Varying r changes the weights of the remaining component sizes without losing that cancellation.",
    "compute": "Group all 10–13 vertex cores by their matching-count vectors. For each nonsingleton group test r=1,2,3,4. Enumerate only core edge subsets: a core component of size j has exact factor W_j(r)=Σ_{i=0}^{rj}(−1)^i binom(rj,i) h_1^(rj−i) h_{j+i}, where h_k=1/(1−q^k). This follows because each core vertex of color c has weight q^c(h_1−q^c)^r. Use the usual core-edge sign and sieve at 3 and 243 modulo 998244353.",
    "progress_signal": "Record the core pair with the fewest unmatched component-size partitions, and whether any r makes their residual sum vanish at both points. Certify a survivor with the two cores, r, and the common integer numerator D_n S_T. Removing all leaves recovers the cores, so nonisomorphic cores certify nonisomorphic outputs."
  },
  {
    "idea": "Add two leaves at each of eight marked tips of a perfect binary tree. Compare markings that agree on every configuration of up to three marked tips but are not related by a tree automorphism.",
    "why": "At a marked tip of color c, interpolate the decoration by the factor 1+y((h_1−q^c)^2−1), with h_1=1/(1−q). The coefficient of y^j depends only on the counts of j-tip subsets in each automorphism orbit. Thus matching those counts through j=3 gives three exact cancellations for all q; only y=1 tests the conjecture.",
    "compute": "Use leaf depths 4 and 5, giving final orders 47 and 79. Generate eight-tip markings recursively as unordered pairs of child markings. Group by orbit counts for subsets of sizes 1, 2, and 3, then compare the full stable values at y=1 within each group. A concrete depth-4 seed uses the four depth-2 subtrees: in each select either two siblings (S) or two nonsiblings (D). Compare SS|DD with SD|SD, where | separates the root halves.",
    "progress_signal": "The seed must tie through y³: three selected tips can reveal the S/D choice in at most one subtree. It is nonisomorphic because the halves contain respectively {2,0} versus {1,1} sibling pairs, and the root is the unique degree-two vertex. Do not reject a pair on a y⁴ mismatch; sieve at y=1 and certify any survivor by its two tip masks and equality of D_n S_T through its full degree bound n(n−1)/2."
  }
]
