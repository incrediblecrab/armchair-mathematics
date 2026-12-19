{
  "action": "deepen",
  "reason": "The searches found only positive gaps. A higher-value next step is to check whether a known extremal theorem settles all orders, starting with the main result of the paper that recounts the conjecture.",
  "hypothesis": {
    "idea": "The conjecture follows if the breadth-first greedy tree minimizes the distance spectral radius for each degree sequence, and that minimum does not increase when the degree sequence becomes larger in majorization order.",
    "why": "Write n−2 = q(Δ−1)+r with 0 ≤ r < Δ−1. Every tree has Σ(deg(v)−1) = n−2. The complete tree concentrates this sum into q entries of Δ−1 and, if r>0, one entry of r. Its degree sequence therefore majorizes every admissible sequence, and its breadth-first greedy realization is exactly the consecutively filled tree.",
    "compute": "Check the source paper and its citations for a direct theorem or for both implications above. Record the exact hypotheses, matrix, and inequality direction; a Wiener-index theorem alone is insufficient. If majorization monotonicity remains unsupported, test it on greedy trees whose sequences differ by one unit transfer. A reversal there challenges only the proof route: report a counterexample to the conjecture only if the rival’s exact upper Perron bound is below the complete tree’s exact lower bound."
  }
}
