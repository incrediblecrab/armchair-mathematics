{
  "action": "deepen",
  "reason": "Test ordinary affine G₂ at all lengths and coranks. At coranks seven and eight, some zero-defect starts had only zero-defect covers but were detected by longer reflections. An exact lower-ideal test targets that distinction without another depth cutoff.",
  "hypothesis": {
    "idea": "For every affine G₂ top w, the set S_w of positive-defect vertices and their upward-edge predecessors is a lower ideal. A failure is equivalent to a single cover x⋖y with y in S_w and x outside S_w.",
    "why": "The existing chamber parametrization gives a route to an exact Bruhat predicate without a G₂ rank criterion. For each chamber state, factor the top into powers of two conjugated translations followed by a fixed suffix; the length formula certifies that concatenating their reduced words is reduced. While reading a subword, only the finite G₂ component is needed to determine each translation increment. The attainable endpoints and block counts are therefore a weighted finite automaton's Parikh image, hence Presburger-definable.",
    "compute": "Compile the subword automata into an exact predicate B(u,w) and cross-check it against direct intervals. For each of the six positive finite roots α, count all integers k satisfying B(t_{kα∨}s_α u,w) by splitting the one-dimensional fiber into disjoint congruence intervals. Sum the six counts and subtract ℓ(w) to obtain q_w(u). Query the cover obstruction in every chamber state. If SAT, recover x,y,w and a positive z≥y, then independently enumerate every upward reflection neighbor of x to certify the witness. If UNSAT, retain the query inputs for audit and limit the conclusion to affine G₂ and its finite parabolic quotients."
  }
}
