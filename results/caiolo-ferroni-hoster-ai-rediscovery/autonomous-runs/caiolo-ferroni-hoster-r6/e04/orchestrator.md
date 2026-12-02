{
  "action": "deepen",
  "reason": "Break the full-fiber condition by retaining just one column over selected points. This changes which flats occur, while preserving enough symmetry to test high ranks exactly without enumerating the flats.",
  "hypothesis": {
    "idea": "Take Q=F₂⁴ and D=F₂ᵈ. Color each nonzero point of Q wide, thin, or absent, with wide set S and thin set T. Retain all (v,s) for v∈D and s∈S, but only (0,t) for t∈T. Require S,T nonempty and S∪T spanning. Search mixed colorings up to GL(4,2), starting at d=5 through 12.",
    "why": "In the full-fiber family, admissibility depended only on the projection W of a flat. A thin point also detects the kernel J of its lift map. Thus flats of the same rank and projection can now have different flag counts. The common separators from epoch 3 are a useful screen, but losing one is not itself a counterexample.",
    "compute": "Encode a flat span X by h=dim(X∩D), W=proj_Q(X), and J=ker(W→D/(X∩D)). A type is realizable when dim(W/J)≤d−h; it is spanned by retained columns exactly when W=span((S∩W)∪(T∩J)) and either h=0 or S∩W is nonempty. Inside X, for a child type (i,U,J') with U≤W, set A=U∩J and require J'≤A. Its multiplicity is [h choose i]₂ · 2^((h−i)dim(U/A)) · ∏_{k=0}^{dim(A/J')−1}(2^(h−i)−2^k): on A the lift must induce an injection A/J'→F₂^(h−i), and on a complement it lifts freely. Use these counts in K⁻¹V. For any Γ not certified by separators, Sturm-count the negative roots of its square-free part. Report a counterexample only with explicit S,T,d, exact coefficients independently recovered from complementary flags, and a negative-root count below the square-free degree after checking Γ(0)≠0."
  }
}
