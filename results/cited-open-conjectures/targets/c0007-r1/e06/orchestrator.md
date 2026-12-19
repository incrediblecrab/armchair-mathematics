{
  "action": "deepen",
  "reason": "At (3,9), excluding all 19-vertex avoiders would give R_ord(K₃,AP₉) ≤ 19 < 20. The previous 20-vertex exclusion does not settle this. Red saturation lets us enumerate unordered candidates from cores of only 10 or 11 vertices before testing their orders.",
  "hypothesis": {
    "idea": "Every maximal triangle-free red graph on 19 vertices satisfying the avoidance bounds has a blue AP₉ in every order. It suffices to test maximal graphs: adding red edges while preserving triangle-freeness cannot create a blue path.",
    "why": "Peeling gives at most 105 blue edges, hence at least 66 red edges. A red neighbourhood is a blue clique, so the maximum red degree d is 7 or 8. Choose a degree-d vertex v, put C=N(v), and let H be the remaining 18−d vertices. For each c in C, N(c)∩H is a maximal independent set of H: every nonneighbour x in H needs a common red neighbour with c, and that witness can lie neither in C nor at v. Thus H and a multiset of d maximal independent sets determine the whole graph. When d=7, the degree sum forces exactly one degree-six vertex and all others degree seven.",
    "compute": "Enumerate all unlabelled triangle-free cores H of the two indicated sizes and all such multisets, allowing repetitions. Filter by maximum degree d, at least 66 edges, independence number at most eight, and red maximality; deduplicate isomorphic outputs. For each survivor, solve for a total order, blocking each discovered blue AP₉ by a clause forbidding the relative order of its nine vertices. A surviving order gives a directly checkable 19-vertex witness consistent with equality. For a refutation, retain a reproducible exhaustive catalogue and checked UNSAT proofs for every survivor."
  }
}
