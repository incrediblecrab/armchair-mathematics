{
  "action": "deepen",
  "reason": "Slacks 6 and 7 are the first unresolved cases. Their shifted-type graphs are independent of p and q, so one maximal-clique enumeration per slack tests all parameters. The exact product comparison identifies where to look first.",
  "hypothesis": {
    "idea": "A nonproduct clique may beat both competing product splits near q = 3p, or near p = q where the two orientations of the interior split tie.",
    "why": "Assume p ≤ q and write the slack as 6+e. After removing the free-bit factor 2^e, the best product is max(A,B), where A=L(q+6,3) and B=(p+3)L(q+4,2); the reversed splits are no larger. Exactly 6(A−B)=(q−3p)(q²+9q+22)+10q+54, so the split transition can be located without a numerical approximation.",
    "compute": "Enumerate maximal cliques of the two shifted-type graphs and deduplicate their cubic weight polynomials. Test q=3p−1, 3p, p, p+1 first, then compare each polynomial against 2^e max(A,B) over the full integer regions. For a strict win, output p,q and the clique types, verify every prefix inequality including self-pairs, and give the exact cardinality and product benchmark. A finite grid with no win is not an all-parameter certificate."
  }
}
