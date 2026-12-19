{
  "action": "deepen",
  "reason": "At n=29, a strict counterexample cannot contain even one hole with a two-element witness mask. A matching argument rules these out and gives a stronger screen for the first unresolved order.",
  "hypothesis": {
    "idea": "Search the remaining affine classes at n=29 after discarding all masks of size at most two. A two-witness hole would force the entire family into two stars, whose union cannot support a strict win.",
    "why": "Let A,D be distinct translates of C, K=A∩D, and d=|A∖D|. At most d+1 translates lie between K and A∪D: apply Cauchy–Davenport to K minus their shifts if K is nonempty, or to C plus their shifts otherwise (then |A∪D|=2|C|<29). Match holes exclusive to the A-star to incompatible holes exclusive to the D-star by complementing their K-parts. For an exterior part of size j, use a partner of size d−j when 0<j<d. Their union has size |C|, so compatibility requires it to equal one of at most d−1 intermediate translates other than A,D. Each forbids just one exterior pairing. The complete bipartite level has binomial(d,j)≥d edge-disjoint perfect matchings, so one survives. Pair full exterior parts together; their union is too large to fit. This bounds every compatible family in the two stars by 2^|C|.",
    "compute": "For each unresolved C and possible minimum mask size r≥3, count T_r=#{H⊆C: |W(H)|≥r}. A minimum mask meets every selected mask, so its r stars cover the family and |I|≤rT_r. For surviving r, fix a minimum mask up to translation and solve the exact weighted clique problem on masks meeting it of size at least r. Certify any surplus with maximal holes, a covering shift for every pair, and the exact size of the union of their power sets."
  }
}
