{
  "action": "deepen",
  "reason": "The Vámos search excluded all block sizes for a model in which every three full blocks span. Change the flat structure instead: two adjacent triangles of a four-rim wheel share a spoke, and even their union is nonspanning. This gives interacting constraints while keeping the rank-twelve computation tractable.",
  "hypothesis": {
    "idea": "Let W be the wheel on a four-cycle and a hub, with eight edges indexed by E. For an edge permutation π, set ρπ(A)=2r_W(A)+r_W(π(A)), where r_W is graphic rank. Take disjoint blocks B_e of sizes m_e≥3 and the free-expansion matroid with rank r(X)=min_{A⊆E}(ρπ(A)+Σ_{e∉A}|X∩B_e|). Test whether misaligning the third wheel's triangles with the first two produces a nonreal gamma root.",
    "why": "The sum of graphic rank functions is an integral polymatroid, so the construction gives actual matroids. Two adjacent triangles have union of rank three in W, hence their five full blocks have rank at most 2·3+4=10 even after permutation, strictly below twelve. Permuting the third copy changes the ranks within these overlapping constraints; unequal block sizes change their flag counts.",
    "compute": "Reduce π up to wheel automorphisms on both sides. Start with m_e=3, then enlarge blocks on the shared spoke and on edges where π breaks a triangle, varying their sizes independently. Each block has singleton capacity three, so a flat contains zero, one, two, or all of its elements: at most 4^8 flat types. Compute H* exactly by QH*=Z with binomial containment multiplicities. Use square-free factorization and Sturm counts on the degree-at-most-five gamma polynomial. For any failure, report π, all eight sizes, the exact H*, and a multiplicity-aware Sturm count on H* itself."
  }
}
