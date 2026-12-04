[
  {
    "idea": "A t=2, cover-number-two host was lost when row masks were grouped into profiles. Test that possibility without generating any masks.",
    "why": "There is an independent encoding: for every edge xy of F, some set of m−2 vertices avoiding x and y must meet every other edge of F. Deleting that set leaves exactly xy and s isolated vertices. This is equivalent to the common-s-clique screen, and all witnesses must work on one shared graph.",
    "compute": "For 4≤s≤8 and 1≤d≤8, encode F on s+d+3 vertices with no isolates and a named maximum-degree root of degree d. Its s+2 nonneighbors induce J; name a two-cover of J and forbid a one-cover. Require e(F)≥C(d+2,2)+1 and encode the deletion-set condition above with m−2=d+1. Shard only by the edge between the two cover vertices and the counts of the four adjacency types to them. Leave every row edge free and request checkable UNSAT proofs.",
    "progress_signal": "Verified UNSAT proofs certify the entire stated box without trusting the 431-profile census. For a SAT graph, test every eligible k at the exact edge threshold: enumerate all s-cliques and search their common neighborhoods for P_k, first in G and then after each missing-edge addition. Only a host passing all those tests is a counterexample."
  },
  {
    "idea": "A high-degree column reuses the same helper rows in many repairs, invalidating a root charge and allowing R>2t+1.",
    "why": "This would invalidate the parameter cutoff before any ledger row is reached. The key distinction is between counting distinct helper vertices, which can be reused, and counting distinct row-edge incidences.",
    "compute": "Audit the charge symbolically. For a column i of degree R>t, partition rows into M masking i and U not masking it; put f=|M| and a=R−t+1. A J-edge repair at i requires an a-clique in U; each row in M needs a neighbors in U to screen its missing edge to i. Thus the proposed debit a(a−1)+af counts U–U incidences and M–U incidences separately. Using exact polynomial identities, decompose the remaining charge into row degree minus mask size and vacant cover slots. Check both root bounds, including the endpoint implication R=2t+1 ⇒ 2c≤t−1, without bounding s or d.",
    "progress_signal": "A debit that cannot be assigned to a distinct incidence or vacant slot identifies a precise realization problem. A verified nonnegative-sum identity instead rules out helper reuse as an escape for every parameter, not just the screened rows."
  },
  {
    "idea": "An admissible integer tuple lies between the higher-t exclusions, particularly where the exact path saturation number changes or an inequality holds at equality.",
    "why": "Auditing exchange distances for listed tuples cannot detect a tuple omitted before that audit. Test the set difference rather than rerunning any listed row.",
    "compute": "Generate tuples from c=m−sat(m,P_k) in Theorem 2.1, D*=C(m−1,2)+c, m=d+t+1, and (m−k)d+C(k−1,2)+1≥D*. Handle m=k separately: a spanning repair leaves at least s−2 original F-isolates. Certify the unbounded tail first: R=2t+1 forces (t−2)(t−3)≤6; otherwise d≤t+3+floor(4/(t−2)). For t≥7 combine the latter with the outsider inequality and exact c, separately for k=3, k=4, k=5 and k≥6. The remaining loop has 3≤t≤6 and d≤13. Subtract each logged exclusion only where its stated hypotheses hold.",
    "progress_signal": "Output either an unmatched (k,m,t,d,R,D*) with the exclusion predicates it misses, or a complete tuple-to-exclusion map with a checked tail bound. An unmatched tuple is a search target, not a counterexample; an empty difference supports equality conditional on the structural exclusions."
  }
]
