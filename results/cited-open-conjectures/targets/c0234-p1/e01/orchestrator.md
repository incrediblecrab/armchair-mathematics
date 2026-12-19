{
  "action": "extremes",
  "reason": "Start with the smallest allowed field, q=4, and prioritize even k. The targets for k=2t-1 and k=2t coincide, but equation (1) imposes one more closure condition at k=2t. An exact count of zero circuits at the target length disproves the conjecture without needing to determine the actual girth.",
  "hypothesis": {
    "idea": "For some even k over F4, no backtrackless circuit of length k+4 survives the final coordinate equation.",
    "why": "Projection from k to k-1 preserves backtracklessness: at each vertex its neighbors are uniquely indexed by their zeroth coordinate, which projection retains. Thus every target circuit at even k must project to one at k-1, but a projected circuit need not lift closed.",
    "compute": "Use F4=F2[t]/(t^2+t+1). Scan k=4,6,..., starting with k<=20. From a left root enumerate all backtrackless paths of length (k+4)/2 via (1), grouping by endpoint. Two paths form a target circuit exactly when they share an endpoint and differ in both their first neighbor and their penultimate vertex. Count those pairs exactly. A zero at the origin is only a lead: certify it by proving all left roots equivalent under automorphisms or by checking every left-root orbit. Retain the first global zero with reproducible counting code."
  }
}
