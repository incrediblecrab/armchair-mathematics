{
  "action": "deepen",
  "reason": "Test width four at scale three, starting with the two box representatives where the doubled count is forced to be five. There the conjecture predicts seven, so eight distinct hives suffice to refute it. This targets a branch mismatch that the scale-two search could not detect.",
  "hypothesis": {
    "idea": "A width-four triple with L(1)=3 and L(2)=5 may have L(3)≥8. If that branch is exhausted, test whether any triple with L(2)=6 has L(3)≠10.",
    "why": "Three lexicographically ordered base hives give at least seven distinct triple sums, so eight is the first possible failure on the linear branch. Conjugation converts the scale-three test into a rank-12 hive problem regardless of the original height.",
    "compute": "Use 30 runs. Start with the two forced-five boxes. Lift each rank-four anchor to rank 12 by subdividing each triangle at scale three and interpolating, giving triply repeated boundary parts. Search for eight distinct integral zero-boundary perturbations. Require their slack demands to hold simultaneously for one feasible integral rank-four anchor in the box; an upper-bound relaxation alone is not a witness. Then process the remaining boxes, tracking L(2) and L(3) for the same boundary. For any mismatch, output the conjugated partitions and independently recount all three scales by the LR tableau rule."
  }
}
