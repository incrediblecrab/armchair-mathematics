{
  "action": "swarm",
  "reason": "A deficit of at least four is equivalent to four exact integer cancellations. Reflection makes two automatic, giving a tractable first search without assuming a counterexample must have reflection symmetry.",
  "hypothesis": {
    "idea": "Search for a nonconstant profile formed by a union of reflected layer pairs {k,n-k}, especially sparse unions whose offsets from the middle stay fixed as n varies.",
    "why": "Define M_j = sum_k (-1)^k binom(n,k)(2k-n)^j F(k). The deficit is at least four exactly when M_0 through M_3 vanish: the centered powers span the polynomials of degree at most three, and binomial weights give the nth finite difference. For a reflected profile, paired terms cancel whenever n+j is odd, leaving only two equations.",
    "compute": "In parallel, run an exact meet-in-the-middle search on the two surviving moments; for sparse fixed-offset families, divide by the central binomial coefficient and find common integer roots of the two cleared numerators; and search unrestricted profiles at small n as a control. For any nonconstant hit, report n, its occupied layers, and the largest d with nonzero forward difference of order d at 0, including its exact value and the vanishing differences above it."
  }
}
