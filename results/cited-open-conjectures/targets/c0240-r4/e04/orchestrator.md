{
  "action": "extremes",
  "reason": "For |D|=7, a strict win requires some nonzero shift h with |D∩(D+h)|≥4, for every n. Otherwise every hole in a nonprincipal family has size at most three, since it needs two covering shifts. Inside any one translate there are at most 7+21+14=42 eligible nonempty holes: each eligible triple must be an entire overlap, and there are at most 14 three-point overlaps because the nonzero overlap sizes sum to 7·6=42. A pair-hole has at most three covering shifts, and every compatible hole lies in one of those translates. Thus the family has at most 1+3·42=127 members, below 128. A downset with no pair-hole has at most 44 members by the difference bound.",
  "hypothesis": {
    "idea": "Search the seven-point complements with overlap at least four, starting at n=14,15,21. These are the only remaining candidates for a strict win at this complement size.",
    "why": "For a shift attaining overlap λ≥4, exactly 7−λ points of D have no predecessor in D along that shift. Thus D consists of full shift cycles and at most three partial runs across the other cycles. This gives a structured search without assuming the shift generates the group.",
    "compute": "Enumerate and affine-deduplicate those run configurations. For each, seek a rank-seven binary certificate and retain the columns. Where none is found, discard uniquely witnessed holes, anchor at each inequivalent pair-hole, and compute the exact maximum compatible downset if the anchor count exceeds 128. Certify any win with maximal hole masks, a covering shift for each pair, and the exact down-closure size."
  }
}
