{
  "action": "team",
  "reason": "Start at k=r, where the target is closest to the length of the standard lower-bound construction. Search both small instances and structured families that can exhibit gaps in attainable zero-sum lengths at larger rank.",
  "hypothesis": {
    "idea": "Test three sources of gaps in parallel: binary sequences whose column matrix has no kernel word of weight 2k; supports consisting of an affine basis plus one or two points, with variable multiplicities; and direct sums of small blocks whose attainable zero-sum lengths omit kq when added together.",
    "why": "The binary formulation gives an exact weight test. A small extension of an affine basis keeps the modular relations enumerable. Direct sums let small-block calculations test large ranks exactly, because a subsequence sums to zero precisely when its restriction to every block does.",
    "compute": "Require length N=kq+r(q-1) in every search. Start with k=r and r+1; include q=3 and q=4 in the nonbinary searches. For any hit, report q,r,k and all support vectors and multiplicities m_g. Certify it by computing the integer coefficient of x^(kq)[0] in the group-ring product ∏_g(1+x[g])^(m_g), with [a][b]=[a+b]. This coefficient counts indexed subsequences and must be exactly zero."
  }
}
