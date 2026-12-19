{
  "action": "team",
  "reason": "The Tits equality case is settled. Three searches can now cover different gaps: remaining sporadic maximal stabilizers, exceptional nonparabolic stabilizers, and small-degree primitive actions of simple classical groups.",
  "hypothesis": {
    "idea": "An untested maximal stabilizer may meet enough conjugacy classes to beat the bound. Tables of marks can test this exactly even when the embedding’s class fusion is unavailable.",
    "why": "For a cyclic subgroup K, all its generators fix a coset of H or none do. Across the conjugates of K, those generators contribute exactly φ(|K|)/|N_G(K)| to δ when the K-mark of G/H is zero.",
    "compute": "Assign one search to each gap and skip previously certified pairs. For each maximal H, apply the order sieve first. For survivors, sum φ(|K|)/|N_G(K)| over conjugacy-class representatives of cyclic subgroups with zero mark, or sum the class sizes at zeros of the actual coset permutation character. For any strict hit, report G, H, the contributing terms, and the integer comparison 325D < 89|G|."
  }
}
