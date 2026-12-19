{
  "action": "deepen",
  "reason": "The neighbor-bound test can search over unknown predecessors, not just check sampled ones. It does not need to guess the successor or bound the rank gap.",
  "hypothesis": {
    "idea": "Search for a primitive first occurrence x and a later nonconstant first occurrence y such that no one-bit neighbor necklace of x first occurs in (rk(x), rk(y)].",
    "why": "The true successor of x must occur in that interval. If the interval contains no neighbor, the successor is nonadjacent in Q_n. Conversely, every graph counterexample with a primitive predecessor gives such a witness by taking y to be its successor. Primitivity rules out the stated exception.",
    "compute": "Encode x and y symbolically in SAT, requiring each to minimize rank over its rotations. Set u=rk(x)<v=rk(y). For each i let T_ik=rk(ρ^k(x⊕e_i)); impose (some k has T_ik≤u) OR (every k has T_ik>v). These comparisons need no explicit minimum. Check the encoding at n=9 with primitivity disabled and (u,v)=(113,146), then search n=38–41 with primitivity enforced. For a hit, recover the least first-occurrence rank w in (u,v] by binary search. Report x, g(w), both rotation minima, C(u+1)=C(w) certifying consecutiveness, and the exact minimum rotational Hamming distance. Count only UNSAT, not timeout, as an exclusion."
  }
}
