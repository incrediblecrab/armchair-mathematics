{
  "action": "team",
  "reason": "The strongest untested cases are interior targets of length four or five. Full columns can be stripped from the source in that many variables: both monic bases shift by a determinant power, and the normalized integral form gains only a product of positive t-integers. Thus (6,4,2) → (4,3,3,2) is a sharper test than its suggested shift (7,5,3,1) → (5,4,4,3).",
  "hypothesis": {
    "idea": "Test three possible failure regimes: four-variable interior coefficients, five-variable coefficients not visible in rank four, and the first nonzero q-layer at large k.",
    "why": "The first two probe cancellation away from the settled edges. The third can turn a single negative Taylor coefficient into an explicit finite-k witness without guessing how large k must be.",
    "compute": "1. For three-row sources through size 18, scan dominated four-row targets of width at least three at k=2,3,4, starting with the stripped pair above. 2. For sources (6,4,3,1), (6,5,3,1), and (7,5,3,2), scan all dominated five-row targets of width at least three at k=2,3,5. 3. For tractable interior pairs compute A=[P_mu(t)]J_lambda(q,t) and its lowest nonzero q-layer F(t)=[q^v]A. Search F(t)/(1-t)^n for a negative Taylor coefficient at degree j. If found, take k=j+1: at degree kv+j no higher q-layer can contribute. Independently recompute any hit at its exact (lambda,mu,k,degree)."
  }
}
