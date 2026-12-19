{
  "action": "deepen",
  "reason": "Test whether repeated-label insertion preserves real stability on the polynomials H that actually arise from trees. Singleton insertion already preserves it, and stability would imply real-rootedness of every row. Homogeneity reduces the full stability test for each H to a one-parameter calculation.",
  "hypothesis": {
    "idea": "Every reachable H is hyperbolic in the direction (1,1,1).",
    "why": "Since H is positive on the positive orthant, this hyperbolicity is equivalent to real stability. It suffices to test h_w(s)=H(s+w,s+1,s-1) for real w: translation and scaling cover every line parallel to (1,1,1) whose last two offsets differ, and continuity covers equal offsets. Symmetry in the last two variables and homogeneity reduce the test to w≥0.",
    "compute": "Enumerate ordered compositions by increasing total size, initially through N=12. Skip a trailing singleton when its parent is certified. For each remaining H, take the squarefree part of h_w in Q(w)[s] and isolate the nonnegative real zeros of its discriminant and any exceptional denominators. Use exact Sturm counts at one rational w in each complementary interval; continuity covers the endpoints because h_w has constant leading coefficient H(1,1,1)>0. If a pencil fails, retain the rational witness and immediately test every actual row of that composition and its short extensions. Report a counterexample only with explicit multiplicities, i, exact row P, and a real-root count below deg(P/gcd(P,P')); a failed pencil alone refutes only the stronger hypothesis."
  }
}
