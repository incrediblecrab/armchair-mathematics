[
  {
    "idea": "Check Ly and Th acting by conjugation on their involutions.",
    "why": "These are the cheapest unresolved tests: each group has one involution class, and its ordinary character table alone determines the answer.",
    "compute": "An element g fixes an involution exactly when C_G(g) has even order. In GAP, with T := CharacterTable(G), compute Sum(Filtered(SizesCentralizers(T), IsOddInt), c -> 1/c). Each summand is the proportion of one derangement class.",
    "progress_signal": "For a sum A/B, the odd-centralizer class labels and 325A < 89B certify a counterexample. Skip J1: the same test already gives 11521/21945 > 89/325."
  },
  {
    "idea": "Check the seven remaining sporadic coset actions whose stabilizers contain elements of every prime order occurring in the group.",
    "why": "These stabilizers are plausible candidates for meeting many classes, and the exact test costs one class fusion per embedding, independent of the action degree.",
    "compute": "Use (M12,M11), (M12,PSL2(11)), (M24,M23), (HS,M22), (McL,M22), (Co2,M23), and (Co3,M23). Take the ATLAS/GAP fusion for the specified maximal embedding H ≤ G, not merely a possible fusion. Sum the sizes of the G-classes absent from its image to get D: precisely those elements fix no coset.",
    "progress_signal": "Record the embedding, omitted class labels and sizes, and test 325D < 89|G|. The control M11/PSL2(11) misses 4A, 8A and 8B, giving 2970/7920 = 3/8, not a violation."
  },
  {
    "idea": "Test Sp(2m,2) on minus-type quadratic refinements, starting at m = 4.",
    "why": "The first simple case, m = 3, gives 4321/13440. This is above the bound but close enough to justify an exact rank-by-rank test without enumerating the group.",
    "compute": "Fix a plus form Q and take F = ker(g−I) for g uniform in O(Q). The desired proportion is the expectation of 2^(−dim F) when Q vanishes on F, and zero otherwise: in the former case g fixes exactly 2^dim F plus forms and no minus form. By subspace Möbius inversion, sum over embedded subspace isometry types W the quantity (1/|O(W)|) times the sum of (−1)^a 2^(a(a−1)/2−dim S) over totally singular S ≤ W, where a = dim W − dim S.",
    "progress_signal": "Recover 4321/13440 at m = 3, then compare the exact fractions at m = 4, 5, … with 89/325. A count of elements with no fixed vector is not the required statistic."
  },
  {
    "idea": "Test PSL_n(4) on k-subspaces for n divisible by 3 and 2 ≤ k ≤ n/2, starting at n = 9.",
    "why": "The nearby projective-line value 2/7 motivates retaining the determinant constraint. Dimension 6 can already be skipped: irreducible lifts and lifts of degree pattern 5+1 both derange for k = 2 and 3. Their disjoint SL proportions alone sum to 222/1365 + 204/1023 > 89/325.",
    "compute": "Use the GL cycle index, grouping monic irreducibles other than x by degree j and root norm in F₄*. Multiplicity r for one irreducible has weight 4^(−jr)/∏_{i=1}^r(1−4^(−ji)). Track total dimension, product of root norms raised to their multiplicities, and attainable dimensions: a primary component of multiplicity r permits 0,j,…,rj. Sum weights with total dimension n, norm product 1, and k unattainable; multiply by 3 to condition on SL. Scalars do not change fixed subspaces.",
    "progress_signal": "The first unresolved outputs are δ(9,2), δ(9,3), and δ(9,4). For the dimension-6 check, the norm-one group has 1365 elements, of which 1365−15−21+3 have degree 6, giving 222 Frobenius orbits; each of the 204 degree-5 irreducibles admits exactly one determinant-correcting linear factor."
  },
  {
    "idea": "Test PSU_n(2) on nonsingular lines for prime n ≥ 7.",
    "why": "Prime-order derangements have small total weight here, but composite orders matter: the first case n = 5 gives 5593/12672, well above the bound. The full-order test is inexpensive at the next primes.",
    "compute": "Use the full unitary group: since 3 does not divide n, it differs from SU only by scalars in this action. A scalar eigenspace contains a nonsingular line exactly when its Jordan partition has a size-1 block. Put P_j = ∏_{a=1}^j(1−(−2)^(−a)) and w(λ) = 2^(−Σ_i(λ′_i)²)/∏_j P_{m_j(λ)}, where m_j counts parts of size j. Form A = Σ_λ w(λ)x^|λ| and its restriction B to m₁ = 0, both truncated at degree n. Replacing the three scalar factors in the unitary cycle index gives δ = [x^n](B/A)^3/(1−x).",
    "progress_signal": "Recover the n = 5 fraction, then test n = 7 and 11 by exact coefficient extraction. Only the full coefficient, not its prime-order portion, can certify a violation."
  },
  {
    "idea": "Close the repeated ²F₄(q) octagon-line proposal with a uniform lower bound for q = 2^(2m+1) ≥ 8.",
    "why": "The degree-2925 action of ²F₄(2)′ attains equality, but three torus types already rule out every larger parameter for this parabolic. No generic character-table summation is needed.",
    "compute": "Use the Ree maximal tori of orders a = q²−q+1 and b± = q²+q+1 ± √(2q)(q+1), with Weyl averaging weights 1/6, 1/12, 1/12 respectively. The odd primes of the line stabilizer divide q²−1. Since gcd(a,q²−1) = 3 and 3 divides a only once, at most three elements of the first torus can meet the stabilizer. Since b+b− = q⁴−q²+1 is coprime to q²−1, only the identity can meet it in either other torus. This bounds the full derangement proportion, not just semisimple elements: in each connected semisimple-element centralizer the number of rational maximal tori equals the number of unipotent elements.",
    "progress_signal": "For q ≥ 8, a ≥ 57 and both b± ≥ 37. Thus δ ≥ (1−3/57)/6 + (1−1/37)/6 = 225/703 > 89/325. Drop this entire line-action family from further searches."
  },
  {
    "idea": "Close the PSL_d(q) projective-line proposal for d ≥ 3 and gcd(d,q−1) > 1.",
    "why": "The near miss PSL₃(4) gives exactly 2/7. An exact bound on the determinant correction shows that increasing the dimension or changing the field cannot produce a violation on lines.",
    "compute": "Let E_j(Q,m) be the jth elementary symmetric sum of Q^(−i), i ≥ 1, each repeated m times. The determinant-filtered cycle index has trivial-character contribution Σ_{j=0}^d (−1)^j E_j(q,q−1). Its terms decrease in magnitude, so truncation after j = 3 gives the lower bound (1−1/S)/3, S = q²+q+1. A nontrivial determinant character of order r contributes zero unless r divides d, otherwise its magnitude is E_{d/r}(q^r,(q−1)/r). For r ≥ 3 this is at most its first symmetric sum, (q−1)/(r(q^r−1)) ≤ 1/(3S). For r = 2, d/r ≥ 2, so the bound is instead 1/(8(q+1)²) < 1/(3S).",
    "progress_signal": "Subtracting at most 1/(3S) for each of the q−2 nontrivial characters gives δ ≥ (1−(q−1)/S)/3 ≥ 11/39 > 89/325 for q ≥ 3. This excludes lines, not the higher-dimensional subspaces above."
  },
  {
    "idea": "Retain A_n on k-subsets as a closed control, not a parameter search.",
    "why": "Complementation reduces to k ≤ n/2. For k = 1, three-term inclusion–exclusion gives δ ≥ 1/3. For k ≥ 2, the supplied short-cycle bound gives δ ≥ (k−2/n)/(2k+1) ≥ 8/25. Neither range can violate the proposed bound.",
    "compute": "For an exact value, enumerate even cycle types of n. For each type, start a bitset at 1 and update b ← b OR (b << j) once per cycle of length j. If bit k is clear, add the class weight 2/∏_j(j^m_j m_j!) to δ. This counts exactly the permutations for which no union of cycles has size k.",
    "progress_signal": "At (n,k) = (7,2), only (7) and (3,3,1) contribute, giving 25/63. The uniform bound 8/25 = 104/325 makes a larger sweep unnecessary. These exclusions support the proposed inequality but do not settle it for all simple transitive groups."
  }
]
