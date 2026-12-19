{
  "action": "deepen",
  "reason": "Test a lift-independent certificate that needs only five pairs in one direction, rather than six. At m=2 it can screen all placements of the two doubled pairs at once; the same certificate applies to m=3,4.",
  "hypothesis": {
    "idea": "Find five disjoint pairs of parity difference d∈K, two more of difference e∈K, and a disjoint four-index row of parity sum d+e. This forces a 12-sum for every lift.",
    "why": "The five pair sums are involutions in d+H. A collision gives a four-sum, which already forces twelve. Otherwise their two-member sums cover H except zero: for each nonzero h∈H, translation by h partitions the eight sites into four pairs, one of which must be fully occupied. Complementing inside the five shows that their three-member sums miss exactly one value of d+H. The two e-pair sums are distinct or give a four-sum. Adding either to the three-member sums therefore covers all of d+e+H, including the negative of the four-row sum. The selected indices total 6+2+4=12.",
    "compute": "Start with e=0: reserve two doubled pairs and search only the 23−2m distinct residual sites, ignoring any other doubled pairs. For each affine site-set representative, mark d≠0 if deleting some four sites of sum d leaves at least five d-pairs. Every plane K meeting the marked set is certified for all doubled-site placements. For missed planes only, restore the actual multiplicities and test the full pattern: delete a four-row of parity r and two disjoint e-pairs, then count available pairs of difference d=r+e∈K. A missed pattern is not a counterexample; report one only from explicit group elements with exact indexed count N₁₂=0."
  }
}
