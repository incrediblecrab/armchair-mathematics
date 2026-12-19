{
  "action": "team",
  "reason": "The Tits equality is not a counterexample, but two order tests can close most remaining Tits actions without class fusions. In parallel, determinant-sensitive unitary actions and untested exceptional parabolics admit exact computations that do not require subgroup character tables.",
  "hypothesis": {
    "idea": "Test three candidates: remaining Tits maximal stabilizers, PSU_d(q) on nonsingular lines with gcd(d,q+1)>1, and maximal parabolics of exceptional groups over F₂.",
    "why": "A Tits stabilizer missing order 13 must contain elements of both orders 5 and 16 to violate the bound: missing 5 also misses 10 and reaches equality, while missing 16 already exceeds it. For unitary groups, the determinant-one restriction can change the answer precisely in the shared-divisor cases. For exceptional parabolics, regular semisimple elements alone may certify exclusion.",
    "compute": "1. Check actual element orders, not subgroup-order divisibility, for each remaining Tits maximal subgroup. Compute class fusion only for survivors. 2. For q=2,3,4,5,7,8,9 and d≤24 with gcd(d,q+1)>1, enumerate unitary primary partitions by centralizer weight, tracking determinant in the norm-one scalars. A derangement has no size-one block at any norm-one eigenvalue. Restrict to determinant one, omit nonsimple parameters, and check that unrestricted partition weights normalize to 1. 3. For each untested maximal parabolic J of ³D₄(2), ²E₆(2), E₆(2), E₇(2), and E₈(2), count regular elements in rational tori whose Weyl class misses W_J F under twisted conjugacy. Their summed mass is a rigorous lower bound. If it falls below 89/325, compute the remaining class contributions before declaring a hit; only an exact count with 325D<89|G| qualifies."
  }
}
