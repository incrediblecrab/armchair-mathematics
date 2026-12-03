{
  "action": "deepen",
  "direction": "notP",
  "reason": "Search Boolean graph properties under vertex relabeling. Unlike two-block symmetry, this leaves many distinct orbits at the same Hamming weight, so a gate can correct majority on selected orbits to cancel high-degree terms. Seven vertices already give a 21-input search with only 1,044 Boolean variables.",
  "hypothesis": {
    "idea": "For n = binom(m,2), seek a graph property f of degree at most an odd D with E[f(X)(1 + Σᵢ Xᵢ)] > √D. Do not require f to be balanced or complement-antisymmetric.",
    "why": "The gate g(z,x) = z f(zx) is balanced, has degree at most D because D is odd, and has singleton sum exactly E[f(X)(1 + Σᵢ Xᵢ)]. Thus a strict hit amplifies by ordinary disjoint composition; no weighted-delay or biased-cycle bridge is needed.",
    "compute": "Start with m = 6,7, then 8. Use one bit b_[H] = (1+f(H))/2 per unlabeled graph. For every orbit representative S with more than D edges impose the exact integer equation Σ_{H⊆S} (−1)^(|S|−|H|) b_[H] = 0, summing over spanning edge-subgraphs. These are precisely the high-degree multilinear coefficient constraints. Search odd D below (E|1+ΣᵢXᵢ|)². Branch by total objective loss from the unconstrained threshold sign(1+ΣᵢXᵢ), charging each flipped orbit its exact size times 2|1+n−2|H||. For any hit, export the orbit bits and verify the degree equations and strict squared gain in Lean before formalizing composition."
  }
}
