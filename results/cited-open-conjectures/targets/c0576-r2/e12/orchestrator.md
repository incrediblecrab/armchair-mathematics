{
  "action": "deepen",
  "reason": "At height 8 on the freely extended Fano dual, the heavy-triple search is complete, but positive line heights without such a triple remain open. A flag-flow test can impose bigness exactly during this search rather than filtering out zero-volume solutions afterward.",
  "hypothesis": {
    "idea": "Test whether the remaining height-8 slice contains an integral nef class with Q≤−1 and positive flow from the empty flag to a complete flag.",
    "why": "Fix nef witnesses and give each edge ℱ→ℱ∪{G} capacity equal to the witness coefficient c_G at ℱ. In the Chow ring, multiplying the flag monomial by D retains exactly these one-flat extensions: incomparable terms vanish and coefficients on ℱ are zero. Iterating gives V as the sum over complete paths of products of their capacities, since every complete flag has degree one. All capacities are nonnegative, so V>0 is equivalent to positive flow for any choice of witnesses.",
    "compute": "Set a=8, require a positive line height, and exclude pairwise-spanning triples of rank-three flats all of height ≥3. Use the exact Euler threshold table for Q≤−1 and the 952 curve cuts. With integral heights and shared rational interval witnesses, maximize conserved flow subject to the linear edge capacities; no strict-inequality tolerance is needed. For a positive optimum, recover all interval witnesses and independently compute V and Q. Otherwise certify infeasibility or an exact zero upper bound for each branch."
  }
}
