{
  "action": "team",
  "reason": "Search for a realizable weighted witness on three fronts. Seven inputs is the first unresolved arity; quartics have a small integer Fourier budget; and a constructive search can preserve Booleanity rather than repeatedly testing infeasible spectra.",
  "direction": "notP",
  "hypothesis": {
    "idea": "Flip inputs and normalize the weights so that ∑ᵢ f̂({i})rᵢ = 1. The target is a Boolean truth table whose every nonzero Fourier mask has squared cost strictly below 1.",
    "why": "For fixed weights the allowed masks form a threshold ideal, without requiring the gate itself to be a threshold function. Conversely, for a fixed truth table the weight search is convex. A strict hit can be certified by rational weights and exact Walsh coefficients.",
    "compute": "1. On seven inputs, enumerate threshold ideals up to permutation. For each, impose Walsh zeros outside the ideal on Boolean truth-table variables and test attainable singleton profiles against the weight constraints. 2. For quartics on 7–14 inputs, use integer coefficients b_S = 8 f̂(S), ∑ b_S² = 64, and zero autocorrelation at every nonzero shift. For each fixed singleton profile, use support-mix certificates as cuts: a certificate using only masks T rules out every completion retaining T. 3. Search constructively by flipping affine subcubes on which the current gate restricts to a signed character. The Fourier change is supported on one explicit coset; retain moves preserving degree four or five and reoptimize weights after each move. For any strict hit, export the truth table and rational weights for Lean before beginning amplification."
  }
}
