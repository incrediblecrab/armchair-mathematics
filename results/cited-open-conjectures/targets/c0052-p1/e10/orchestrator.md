{
  "action": "synth",
  "reason": "Combine the quartic suffix certificate with the interlacing evidence. A separator need not work for every word: it only needs to work for all prefixes of one fixed suffix. This gives a stronger test for sextics without mistaking a failed separator for a counterexample.",
  "hypothesis": {
    "idea": "For even-size sextic slices, a sufficiently long suffix determines two rational separators L<R<−2 that work for every reachable prefix.",
    "why": "Writing S=t³Q(t+1/t), with ascending coefficients A,B,C,D,C,B,A, gives Q(v)=A(v³−3v)+B(v²−2)+Cv+D. An eleven-edge path with N−11 children at its endpoint, labeled breadth-first, gives A>0. Gamma positivity gives Q(−2)≥0. Thus Q(L)≥0 and Q(R)≤0 certify all six slice roots, including multiplicities.",
    "compute": "Work backward from the empty suffix using the weight-12 truncation in p=x−1,y,z. For each suffix, compute Q on every parity-compatible symmetrized prefix monomial. Use exact root isolation to find shared L,R satisfying the two sign inequalities; once found, prune every left extension. For an unbounded leading block r, apply the same sign test to the step-two Newton coefficient polynomials in r, whose nonnegative binomial weights extend the certificate to the whole tail. If the monomial test fails, try actual ordered prefixes on that suffix and require an exact deficient Sturm count on the reconstructed slice before claiming a counterexample."
  }
}
