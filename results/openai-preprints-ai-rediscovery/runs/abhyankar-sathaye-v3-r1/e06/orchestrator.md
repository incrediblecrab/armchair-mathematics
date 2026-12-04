{
  "action": "deepen",
  "reason": "Test a necessary condition on the highest-weight part of F. Unlike pole descent, this uses a translation derivation on the polynomial quotient and requires no choice of lifts that complete F.",
  "direction": "bound",
  "hypothesis": {
    "idea": "For n ≥ 2 and positive integer weights, let H be the highest-weight part of F. If the quotient by F is polynomial, then ℂ[X]/(H) admits a nonzero homogeneous locally nilpotent derivation.",
    "why": "Transport a partial derivative to the quotient by F and filter that quotient by weighted degree. The derivation has a finite filtration shift because there are finitely many generators. At its least integer shift, the induced graded derivation is nonzero and remains locally nilpotent. The associated graded ring is ℂ[X]/(H) because the initial ideal of (F) is (H).",
    "compute": "First formalize the filtration lemma, allowing negative shifts. Test it on H=x³+y³+z³, then on x^a+y^b+z^c with a,b,c ≥ 2 and 1/a+1/b+1/c ≤ 1. A nontrivial additive-group action on this cone would have a nonconstant orbit avoiding its unique singular vertex. Its three coordinate polynomials are pairwise coprime since two vanishing forces the third to vanish. Mason–Stothers then gives M ≤ deg(xyz)−1 ≤ M−1 for M=max(a deg x,b deg y,c deg z). This would exclude every lower-weight perturbation of H, not just the cone itself."
  }
}
