{
  "action": "deepen",
  "reason": "Search from the positive ineligible cover rather than from the old top. For x=bcacd and w=(abc)^4d, that cover is p=bcacbd. Its coset maximum m=pc=bcacbcd has length 7, so it does not contain the unique eligible positive witness y=cacbcacd of length 8. This gives a search region that no enlargement of w can reach.",
  "hypothesis": {
    "idea": "There is a {c,d}-maximal top U above m but not above y for which p still has positive defect, while x and every eligible upward neighbor have defect zero.",
    "why": "For every such U, x<p≤m≤U and d_U(p)=d_U(m). Thus p is a fixed candidate for certifying positivity, and y is excluded by order rather than by a degree change. Positivity at p must still be recomputed.",
    "compute": "Enumerate the {c,d}-maximal tops above m through length 18 by parabolic Bruhat covers, pruning a branch as soon as y≤U. Do not prune when p has zero defect at an intermediate top. Screen for d_U(x)=ℓ(U)<d_U(p); for survivors enumerate every reflection endpoint x<tx≤U in M_J, including noncovers, and compute its degree using all reflections. If this seed is exhausted, repeat on the symmetry-reduced single-witness seeds, using each old positive ineligible cover whose coset maximum does not contain the old witness."
  }
}
