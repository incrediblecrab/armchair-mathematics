{
  "action": "deepen",
  "reason": "For d=8, the one-host benchmark is 256. The overlap bound already excludes maximum overlap at most 4, leaving aperiodic hosts with overlap 5–7. Choosing a largest omission as anchor can shrink the remaining searches without excluding a counterexample.",
  "hypothesis": {
    "idea": "Test whether any remaining eight-point host admits 257 compatible omissions. In a putative winner, choose an omission X of maximum size k, breaking ties by the fewest containing hosts r.",
    "why": "The triple-forcing result gives k≥3, and the two-witness obstruction gives r≥3. Every other omission Y must share a host with X, have size at most k, and lie in at least three hosts. If |Y|=k, it must lie in at least r hosts. These are exact pruning rules.",
    "compute": "Enumerate all eight-point D with a shift h of overlap 5–7 as full h-cycles plus at most three partial runs. Cover all cyclic orders using realizable pair-sum equality strata, not a modulus cutoff. Normalize X⊆D and build its pruned pool. Discard pools of size at most 256; for survivors, refine by triple-sum equalities and test for a 257-clique containing X. For a hit, return n, B=G∖D, the maximal omissions, a containing-host shift for every pair including self-pairs, and the exact size of their downward closure. For a negative result, record stratum coverage separately from clique bounds."
  }
}
