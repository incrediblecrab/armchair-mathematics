{
  "action": "swarm",
  "reason": "Search the remaining tabulated actions in bulk. A table of marks can decide an action exactly even when no subgroup class fusion is available.",
  "hypothesis": {
    "idea": "An untested maximal stabilizer in a small-field exceptional or sporadic simple group may meet classes of total mass greater than 236/325. Prioritize E6(2), ²E6(2), and the remaining sporadics without restricting the scan to them.",
    "why": "Whether an element fixes a coset depends only on the cyclic subgroup it generates. Thus cyclic-subgroup marks give the exact derangement count, not just a bound from missing element orders.",
    "compute": "Split untested groups among workers. For each available table of marks and maximal H, sum D = Σ [G:N_G(C)]φ(|C|) over conjugacy representatives of cyclic C with zero fixed cosets on G/H. For groups without marks, use verified coset permutation characters or stored class fusions and sum the missing class sizes. Check the Tits line action gives margin zero. Report the smallest margins 325D−89|G|, with G, H and the contributing rows or classes for any negative margin; distinguish unavailable data from exclusions."
  }
}
