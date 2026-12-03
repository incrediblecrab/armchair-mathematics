{
  "action": "deepen",
  "reason": "The near-tight regime λ₂ ≥ (n−4)/2 reduces to a structured class. Let q be the number of negative eigenvalues and g=λ₁−λ₂. Expanding the trace gives Δ=2m−2λ₁(λ₂+1)=2λ₂−q+g²+Σ_{λᵢ<0}(λᵢ+1)²+Σ_{i≥3, λᵢ>0}λᵢ(λᵢ+2). Thus a violation needs q≥n−3. An induced odd cycle of length ≥5 in G or its complement forces λ₃≥(√5−1)/2 by interlacing, so q≤n−3 and λ₃(λ₃+2)>1 already makes Δ positive. Hence any survivor is perfect and has independence number at most three.",
  "hypothesis": {
    "idea": "Test the remaining case of an independent triple S with exactly three nonnegative eigenvalues, allowing asymmetric neighborhoods rather than mirrored fringes.",
    "why": "Perfect graphs with independence number at most two are covered by two cliques. Balanced covers were excluded earlier; an unbalanced cover gives λ₁≥(n−1)/2, which suffices since Σ_{λᵢ<0}λᵢ²≥2(λ₁+λ₂)−q≥2λ₂+1. For an independent triple, write B=A[S,V\\S] and C=A[V\\S,V\\S]. Block inertia forces C to be negative definite on ker B. Consequently each equal-neighborhood class into S is a clique, and cuts between classes cannot contain a 2-by-2 checkerboard: differences of the corresponding coordinate vectors would give a nonzero kernel vector with quadratic form zero.",
    "compute": "Enumerate the eight neighborhood classes using nested neighborhoods across each pair of classes, compress repeated twins, and reject candidates failing the kernel test or Δ<0. For a survivor, certify R<t by rational radical bounds and certify two positive eigenvalues of A−(t−1)I by exact inertia. Only those last two checks establish a counterexample."
  }
}
