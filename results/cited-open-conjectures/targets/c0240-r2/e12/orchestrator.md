{
  "action": "deepen",
  "reason": "Six-sets are the smallest unresolved patterns at n=35. The order-seven subgroup gives a six-dimensional code search with only five translate tests and no need to choose a five-set parent.",
  "hypothesis": {
    "idea": "Test whether the remaining six-sets admit basis columns in F₈². Write i=j+5k with 0≤j<5 and 0≤k<7. For primitive β in F₈, assign column (a_j β^k, d_j β^(ek)), trying e=3 and e=1.",
    "why": "Shifting by five applies the same invertible map to every column, so only B+t for t=0,…,4 need testing. For fixed a, each translate whose first coordinates have binary rank three has exactly seven nonzero binary relations. The second coordinates must break all seven. Thus finding d requires avoiding at most 35 hyperplanes, not searching arbitrary binary matrices.",
    "compute": "Enumerate a up to nonzero field scaling: there are (8⁵−1)/7=4,681 choices. Skip a if any of the five first-coordinate ranks is below three. For every remaining relation λ on B+t, exclude all projective d satisfying Σ_{i∈B+t} λ_i β^(e k(i)) d_{j(i)}=0; a zero functional excludes every d. Use bitsets over the 4,681 candidate points and reuse successful (a,d,e) across classes. For each witness, verify 64 distinct subset XORs on all 35 translates and save the seeds. This certifies maximum size 2²⁹ by the coset bound. Report uncovered classes separately: failure of this code search is not a counterexample."
  }
}
