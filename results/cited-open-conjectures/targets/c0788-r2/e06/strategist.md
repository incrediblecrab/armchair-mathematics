[
  {
    "idea": "n=8: a 17-point set invariant under coordinate swap, with exactly one point on the diagonal.",
    "why": "The reported evidence favors the conjecture, but this family is small enough to settle outright. Unlike inverse pairs, a swap pair (u,v),(v,u) contributes the variable diagonal weight u+v in both coordinates.",
    "compute": "Translate the diagonal point to (0,0). Choose eight unordered pairs {u,v} from the 28 with 0≤u<v<8, giving 3,108,105 candidates. Prune a branch if four chosen weights sum to 0 modulo 8: their eight points already witness failure. For the rest, maintain exact subset-sum reachability by cardinality through 8, inserting the two orientations as distinct points.",
    "progress_signal": "Count families passing the four-weight test and then the full reachability test. For any survivor, publish its eight pairs and independently count the 8-point zero sums by integer DP; only a count of zero qualifies."
  },
  {
    "idea": "n=15: a 29-point subset of a thin oblique lattice strip whose slope has denominator 17 rather than a divisor of 15.",
    "why": "A zero sum requires the centroid of the 15 chosen integer representatives to be a lattice point in the strip. The rounding carries correlate the two coordinates without assuming the CRT double-graph structure tested in the log. Four deletions can be optimized jointly rather than extending a prescribed core.",
    "compute": "For a in {3,5,7}, s in {0,8}, and x=0,...,14, put t=floor((ax+s)/17). Include (x,t) and (x,t+1), plus (x,t+2) at the four x with largest remainders (ax+s) mod 17. Reduce modulo 15. Each container has 33 distinct points; test all 40,920 four-point deletions. Reuse integer count tables: removing p gives F_new(k,r)=F_old(k,r)-F_new(k-1,r-p), in increasing k. For the fourth deletion only F_new(15,0) is needed.",
    "progress_signal": "Record the exact minimum count and minimizing four deletions for each (a,s). A positive minimum excludes every 29-set in that container; a zero supplies explicit parameters to reconstruct and recount the witness from scratch."
  },
  {
    "idea": "n=16: take three of the four lifts of each of eleven distinct sites modulo 8, allowing a different missing two-bit label at every site.",
    "why": "These are punctured fibres of the noncyclic kernel of reduction modulo 8, not parity runs. Two partially selected fibres force every high-bit sum, but a single partial fibre leaves exactly one forbidden label. That makes it possible to test all 4^11 choices of missing labels without enumerating them.",
    "compute": "Choose respectively 3,3,3,2 sites q modulo 8 above the four residues (0,0),(1,0),(0,1),v modulo 4. Trying all 13 remaining v gives 4,992 supports. Use representatives q in {0,...,7}² and lifts q+8u for u in F₂² except m_q. Run occupancy DP for 0≤k_q≤3, total 16, and sum k_q q=0 modulo 8, tracking the number of partial fibres capped at two. Reject a support if two partial fibres are attainable: each offers three high-bit sums, and two such sets add to all of F₂². Otherwise every qualifying occupancy has five full fibres and one singleton j. To avoid zero, impose m_j + sum_full m_q = (sum k_q q)/8 modulo 2, coordinatewise, for every such occupancy.",
    "progress_signal": "Report how many supports survive the two-partial test and how many resulting binary linear systems are consistent. A solution specifies all 33 points; certify it independently by computing the integer count of 16-point subsets summing to (0,0) modulo 16."
  }
]
