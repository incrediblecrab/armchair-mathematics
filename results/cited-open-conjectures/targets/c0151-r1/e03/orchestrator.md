{
  "action": "deepen",
  "reason": "The switched rook graph can be tested without guessing another weight pattern. A violating simplex maximizer has at most 13 occupied cells, and its weighted-degree constraints also exclude neighborhoods of the balanced-triangle equality cases on every non-3-colorable support.",
  "hypothesis": {
    "idea": "Every independent-cell blow-up of the switched 4×4 rook graph satisfies (3), including those with unrestricted asymmetric weights.",
    "why": "Normalize the weights to sum to one. At a violating maximizer, every occupied cell has weighted degree greater than 4/9. For any triangle in a non-3-colorable support, some other cell sees at most one triangle vertex: otherwise grouping cells by their unique missed triangle vertex gives a 3-coloring, since the graph is K₄-free. At balanced weights on that triangle the exceptional cell has weighted degree at most 1/3, strictly below the cutoff.",
    "compute": "Enumerate supports of size at most 13 up to automorphism. Discard budget-partitionable supports and those for which Bw ≥ (4/9)1 is infeasible on the weight simplex. On each survivor, first bound wᵀBw exactly over that polytope: an upper bound of 16/27 suffices by 4-colorability and Ando–Lin. Do not treat larger density as a violation. For the remaining regions, use rational PSD corrections R to bound P by Σᵢⱼ wᵢwⱼ(Bᵢⱼ+Rᵢⱼ)², subdividing where needed. If a numerical weight gives positive slack instead, scale a nearby rational weight to integer cell sizes, enumerate the support clique number, and isolate the positive roots of B diag(w) with multiplicities to certify the strict inequality in the original scale."
  }
}
