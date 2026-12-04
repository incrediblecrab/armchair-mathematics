{
  "action": "deepen",
  "reason": "Search an entire family through order 42 in which two pole tests are guaranteed to tie. This targets trees the specialization is structurally less able to separate, rather than pairs that merely agree on many low-weight coefficients.",
  "hypothesis": {
    "idea": "Look for a collision among trees whose vertices all have degree 1 or 3. Enumerate them by taking each unlabeled subcubic tree C on m=10 through 20 vertices and attaching 3−deg_C(v) leaves at each vertex v. The resulting tree has 2m+2 vertices, and deleting its leaves recovers C, so distinct cores certify nonisomorphism.",
    "why": "For n=2m+2, a connected (n−1)-vertex subtree omits one leaf, and a connected (n−2)-vertex subtree omits two leaves: an omitted pendant pair would require a degree-2 vertex. Thus every tree at fixed m has identical primitive-root residues at orders n−1 and n−2. At order n−3 the omitted forest is either three leaves or a pendant three-vertex path, so even this residue agrees whenever the cores have the same number of leaves.",
    "compute": "Compare all trees at each m globally. In the rooted recursion on C, account for the added leaves with the factor (1/(1−q)−z)^(3−deg_C(v)). Bucket S_T at q=3 modulo 998244353, then retest ties at q=7 modulo 167772161. For every surviving pair, retain both core edge lists and compare the integer polynomials D_n S_T exactly. Report the number of cores and surviving pairs per order so the scope of any exclusion is explicit."
  }
}
