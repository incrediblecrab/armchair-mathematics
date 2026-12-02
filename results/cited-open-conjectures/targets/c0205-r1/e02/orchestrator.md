{
  "action": "deepen",
  "reason": "At k=3, n=12 is the first unresolved order. An example there would settle the higher-k analogue negatively, not refute the quoted k=2 theorem.",
  "hypothesis": {
    "idea": "One of the nine unresolved interface shapes admits a digraph in which the indegree-3 and outdegree-3 vertex sets are disjoint and every heavy arc is critical.",
    "why": "For a heavy arc u→v, encode a witness partition L,S,R with u in L, v in R, |S|=2, and u→v the only arc from L to R. Both L and R have size at least two by the endpoint degrees. A useful pruning rule follows: every s in S must receive an arc from L minus {u} and send an arc to R minus {v}. Otherwise one of those nonempty sets has at most two external out- or in-neighbors, contradicting strong 3-connectivity.",
    "compute": "Regenerate and record the shape list rather than relying on the unreported case split. Encode the witness partitions and add connectivity cuts whenever a deletion test fails. For any solution, output adjacency masks, degree pairs, an independent strong-connectivity check for all 79 deletion sets of size at most two, and a cut witness for every arc. For exclusions, retain the encoding and checkable UNSAT proofs; count timeouts as unresolved."
  }
}
