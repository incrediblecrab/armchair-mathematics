{
  "action": "deepen",
  "reason": "Seven odd multiplicities is the first open case in C₃⁷. A 15-term subsequence and its 14-term complement split the seven singletons, so one side uses at most three. This gives an exact test using only singleton, pair and triple sums.",
  "hypothesis": {
    "idea": "Every critical sequence S=U²W with 11 indexed pairs and seven distinct singletons has a 15-term zero sum. Allow pair values to repeat or overlap W.",
    "why": "Let h=ΣS and let R_i be the sums of i-term subsequences of U². Avoidance is equivalent to two exclusions for every B⊆W of size j≤3 and sum b: −b∉R_(15−j) and h−b∉R_(14−j). The first tests a 15-set directly; the second tests whether its complement sums to h. Together they cover every choice.",
    "compute": "Enumerate normalized 11-pair cores, including larger projected kernels. Discard cores with two disjoint zero triples or 0∈R_15. For each remaining total h∉R_14 up to core symmetry, search for seven distinct values summing to h−2ΣU. Extend partial sets by intersecting bitsets of values allowed by both exclusions with each previously chosen subset of size at most two. For any survivor, output U and W and independently compute the indexed coefficient N₁₅; zero certifies failure at k=5 since D(C₃⁷)=15."
  }
}
