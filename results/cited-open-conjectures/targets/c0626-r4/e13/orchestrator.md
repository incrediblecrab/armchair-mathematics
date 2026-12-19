{
  "action": "deepen",
  "reason": "Test the one-pair case first. Its 21 odd-multiplicity parity sites guarantee six disjoint pairs in some nonzero direction d of K=G[2]/2G: distributing 21 sites among the eight K-cosets gives at least 18 within-coset pairs, split among three directions. The missing condition is a disjoint six-term row of parity d, which can be tested without enumerating lifts.",
  "hypothesis": {
    "idea": "Every one-pair profile admits six terms of parity sum d and, outside those terms, six disjoint pairs of parity difference d, for some nonzero d in K. This would force a 12-sum in every lift.",
    "why": "The six pair sums are involutions in one coset of H=2G. If two coincide, their four terms sum to zero, which already forces a 12-sum. Otherwise their triple sums cover that entire coset: in H=F₂³ each target has seven distinct unordered triple representations, and deleting two points destroys at most six. Thus three whole pairs cancel the chosen six terms.",
    "compute": "Enumerate 21-site sets up to AGL(5,2), then add the repeated pair at a site p, including p already in the set. For each six-index row compute its parity sum d≠0. Mark d if the remaining multiplicities admit six d-pairs, counted exactly by summing min(m_u,m_{u+d}) over the 16 site pairs. Test whether the unmarked directions contain a triple {a,b,a+b}; if not, every possible kernel plane K is covered. For surviving planes, five disjoint d-pairs still force every disjoint parity-zero eight-row to sum to zero, giving linear constraints on lifts. Only an explicit lift with exact N₁₂=0 counts as a counterexample."
  }
}
