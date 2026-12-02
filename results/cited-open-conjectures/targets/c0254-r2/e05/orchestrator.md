{
  "action": "deepen",
  "reason": "The two-terminal closure does not settle gluing across three-edge cuts. Petersen and AAA supply a concrete constraint there: deleting a vertex from either graph cannot leave three black neighbors in a legal coloring with D=1. Restoring the vertex white would give a bisection, which both graphs exclude.",
  "hypothesis": {
    "idea": "A chain of three-edge sums mixing Petersen and AAA may propagate their imbalance constraints strongly enough to exclude both D=0 and D=2.",
    "why": "The missing boundary state gives a mechanism to test, not just a choice of graphs. Three-edge gluing couples all three port colors and loads; the key question is whether mixed-color port states always let the two ends balance.",
    "compute": "Use end caps H−v and chain cells H−{x,y}, with H either Petersen or AAA and x,y nonadjacent. Glue exposed neighbor triples by each of the six bijections. After each extension retain the exact attainable D values by ordered port colors and internal loads; when x and y share a neighbor, count both attachments at that same vertex. Test every cap closure, merging identical open tables and retaining construction witnesses. Continue to table closure or the search budget. For any apparent failure, reconstruct the simple cubic graph and independently certify unsatisfiability at black counts n/2 and n/2+1."
  }
}
