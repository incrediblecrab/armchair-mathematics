{
  "action": "deepen",
  "reason": "The rank-9 two-plane example has a nonzero mixed term but common root separators for all multiplicities. Adding a third plane preserves that benchmark and lets us test whether the interaction changes when it meets the first two planes at the same point rather than at distinct points.",
  "hypothesis": {
    "idea": "Use the rank-9 coordinate basis, one generic column on each of {1,2}, {2,4,6,7}, {1,3,5,7,8,9}, and m,n,p generic columns on {1,2,3}, {3,4,5}, T respectively. Test T={3,6,8} (common point) and T={5,6,8} (chain). Take all supported entries algebraically independent over Q.",
    "why": "A nonreal root in a normalized large-multiplicity limit persists at finite integer multiplicities. This gives a stronger screen than incompatible separators among individual difference rows, which need not correspond to any matroid.",
    "compute": "For each T, recover G on the binomial basis from {0,1,2}³: in a flag, at most two labels from each plane can appear before the flat contains that plane. For each nonempty subset of parameters, set those parameters equal to N and take the leading coefficient in N, keeping the others at small integers. Test these limit polynomials by squarefree Sturm counts. For a deficient limit, double N until the finite polynomial fails; also screen unequal finite triples directly. Certify any hit by independent kernel inversion on flat orbits and an exact root count for H*."
  }
}
