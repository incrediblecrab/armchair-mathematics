{
  "action": "team",
  "reason": "Search for gaps without a degree cutoff, and distinguish that mechanism from a coefficient valley on gapless support. Keep the separator test as an independent route: it already exhibits negative summands, but not a negative total.",
  "hypothesis": {
    "idea": "Test three mechanisms in parallel: an isolated exponent jump on a common face of compatible factors; competing lifts on such a face; and a realizable separator weight that exposes a valley in a new left product.",
    "why": "Choose a face by minimizing a weight w with w_j=0. Every monomial in a fixed j-slice has the same weight, so a slice meeting the minimizing face lies entirely on it. If each factor has just two terms on its face, their exponent differences form a matrix D. Delete row j to get P. If ker_Z(P)=Zz and Dz=d e_j with |d|>1, powers |z_i| give a slice with exactly two occupied positions: the two opposite box corners separated by z. This disproves unimodality without searching powers.",
    "compute": "1. Enumerate compatible factors and pairs of support exponents, prioritizing triangulations with branching dual trees. Test the integer-kernel criterion, then exact feasibility of a common w tying each pair strictly below all other terms. 2. For feasible binomial faces with dim ker(P)=2, sum the exact binomial weights over the bounded integer lifts at three consecutive q; prioritize cases where a lift first appears at an outer q. 3. Change the separator's left triangulation or crossing pattern, screen for a negative fixed-sum prefix, and test those tables against actual right-factor kernels. For any hit, independently recompute by Ptolemy and report the seed, powers, all fixed exponents, and the failing slice."
  }
}
