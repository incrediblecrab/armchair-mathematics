{
  "action": "deepen",
  "reason": "The rank-twelve wheel test repeated one summand. Three distinct rank-four summands can place short circuits on different, overlapping supports, changing the nonpaving intervals while keeping the gamma polynomial at degree at most five.",
  "hypothesis": {
    "idea": "On [8], take ρ(A)=r_W(A)+r_V(πA)+r_F(σA), where W is the four-rim wheel matroid, V is the Vámos matroid, and F is AG(3,2). Use disjoint blocks B_e of sizes m_e≥3 and the matroid rank r(X)=min_{A⊆[8]}(ρ(A)+Σ_{e∉A}|X∩B_e|).",
    "why": "Relative relabelings vary the overlap of wheel triangles, Vámos circuit-hyperplanes, and affine planes. Unequal block sizes can amplify selected overlaps. The earlier quintic separators give an exact filter: passing excludes a candidate; missing a separator does not establish a counterexample.",
    "compute": "Reduce relabelings by the summands’ automorphisms. Start with all m_e=3, then enlarge blocks on circuit intersections. For each tested relabeling, use the shifted-binomial expansion: if every coefficient polynomial passes the weak separator signs and the base term passes strictly, exclude all block sizes at once. Otherwise test actual integer size vectors, not isolated expansion coefficients. For any apparent failure, record both permutations and all eight sizes, rebuild H* by QH*=Z, and certify a nonreal pair by exact square-free factorization and Sturm counts with multiplicities."
  }
}
