{
  "action": "deepen",
  "reason": "At 20 planes the only unresolved rank-three block types are (1,7,12), (1,8,11), and (1,9,10). A weighted incidence bound can test all three before enumerating covers: unlike a multiplicity count, it distinguishes a red secant with a blue owner from a blue secant with a red owner.",
  "hypothesis": {
    "idea": "The weighted orbifold Bogomolov–Miyaoka–Yau inequality rules out all-unsafe incidence profiles that survive the unweighted screens, or reduces them to a tractable set of owner assignments.",
    "why": "In the dual projective line arrangement, give the singleton, red lines, and blue lines separate rational weights totaling 3 across all lines. Equal weights are admissible for every 20-plane profile: no crossing has more than 13 lines, so its weight is at most 39/20 < 2. Varying the weights tests the same profile against a family of necessary inequalities.",
    "compute": "Enumerate profiles passing the existing screens, retaining the majority color at each crossing. For weights in [0,1] totaling 3, let s_X be the sum and m_X the maximum at crossing X. Subject to every s_X ≤ 2, Langer's local bounds and orbifold BMY require Σ_X [s_X² − max(0,2m_X−s_X)²] ≥ 12. Minimize the piecewise quadratic exactly over the two free weights; record a rational violating weight vector for each exclusion. Send survivors to coupled owner and sweep tests without dropping order orbits. A surviving profile is not a counterexample: require exact coordinates, a verified nice partition, and a polynomial or join obstruction for every candidate base."
  }
}
