{
  "action": "deepen",
  "reason": "At every remaining split, two near-period shifts cost at most 122, but the double of an active step costs at least 130. This rules out whole families of step triples without a separate common-mask search for each triple. It also links the step search to the actual even part E.",
  "hypothesis": {
    "idea": "Test whether additive incompatibilities among active steps, together with the requirement that E forces those steps, exclude all eight splits at N=1024.",
    "why": "Let K be the signed active steps, S={0}∪3K, and d(t)=|(J+t)∖J|. For k∈K, the pairs of selected endpoints at distance 2k have distinct omitted midpoints, so d(2k)≥2o−512≥130. Also J∩(J−k) and its translate by k are disjoint subsets of J, so d(k)≥⌈o/2⌉≥161. But d(s)≤D=1024−3o≤61 on S. Thus (S−S)∩(K∪2K)=∅. Moreover S∩E=∅: for s∈S, H=J∩(J−s) has size at least o−D>256, hence H−H is the whole group. If s∈E, any b,b+s∈E would then complete a mixed cube; such a pair exists since |E|>256.",
    "compute": "For each o=321,…,328 build a Boolean feasibility model on Z_512 for E and sign-symmetric K. Enforce the split-specific parity and forced-step bounds, k,2k∈E ⇒ k∈K, S∩E=∅, and the difference exclusions above. Normalize one odd active step to 1 by dilation. Use the actual D for each split: forbid longer sums from S whenever their subadditive cost is still below the relevant lower bound for d(k) or d(2k). For surviving step sets, test a common weight-o mask J; feed infeasible subsets back as cuts. For a feasible J,E, reconstruct A and separate actual cube constraints until infeasibility or an explicit 641-point set with exact ordered cube count zero. Retain checkable infeasibility certificates; a surviving step set alone is not a counterexample."
  }
}
