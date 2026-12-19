{
  "action": "team",
  "reason": "The searches found survivors but did not establish whether the rows have enough roots, counted with multiplicity, to cover all nonresidues. Three exact inequalities can distinguish insufficient roots from roots concentrated on the same candidates.",
  "hypothesis": {
    "idea": "Test three possible survival criteria in parallel: the total root count is too small; one quadratic-character class has too few hits; or overlaps among rows rule out coverage by the third-order inclusion-exclusion bound.",
    "why": "For each nonresidue c, let m(c) count the rows vanishing at c. A cover requires at least one hit per candidate, both globally and separately in the classes defined by the sign of the Legendre symbol (c−1 | p). This split is natural because 4(c−1) is the discriminant of the Legendre generating-function denominator 1−2xt+t² at x²=c.",
    "compute": "For every odd prime p≤5000, put n=(p−1)/2 and compute m(c) by the exact Q recurrence. Test (1) Σm(c)<n; (2) Σ_{c∈A}m(c)<|A| for either character class A; (3) Σ[m(c)−binom(m(c),2)+binom(m(c),3)]<n, an upper bound on distinct hits. Report the first prime where each criterion fails and the primes closest to passing all three necessary conditions for coverage. Failure of a criterion is not a counterexample: only if every m(c)>0, independently verify that ∏_{r=0}^n Q_r(Y) has zero remainder modulo Y^n+1 over F_p."
  }
}
