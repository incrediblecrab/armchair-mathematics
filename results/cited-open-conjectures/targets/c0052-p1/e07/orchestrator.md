{
  "action": "deepen",
  "reason": "The stability obstruction is not a tree polynomial, and its failing line is not a slice. For reachable polynomials, one parameter suffices to test stability exactly, rather than sampling directions.",
  "hypothesis": {
    "idea": "Every normalized polynomial P_w(X,Y,Z) reachable from an ordered multiplicity word w is real stable, even though E_2 does not preserve stability on the full cone.",
    "why": "P_w is homogeneous and positive on the positive orthant, so stability is equivalent to hyperbolicity in direction (1,1,1). Translation and scaling reduce every parallel line with unequal Y,Z offsets to H_q(s)=P_w(s+q,s−1,s+1); equal offsets are a limit. Thus real-rootedness of H_q for every real q certifies all slices of w by coefficient extraction.",
    "compute": "Test ordered compositions by increasing N through 12. For each H_q, take its square-free part in s over Q(q), isolate the real zeros of its discriminant and all exceptional denominators, and use exact Sturm counts at one rational q per complementary interval. The leading coefficient of H_q is the positive constant P_w(1,1,1), so passing intervals cover their endpoints by closure. At the first failing word, test its slices and those of extensions by ordered suffixes of total size at most 8. Report a conjecture counterexample only with the word, i, exact slice coefficients, and a multiplicity-aware real-root count below the degree; a bad line alone refutes only the stronger hypothesis."
  }
}
