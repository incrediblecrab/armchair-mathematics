[
  {
    "idea": "Run the sporadic class-table sweep first. Test (M11, PSL₂(11)), (M12, M11), (M12, PSL₂(11)), (M24, M23), (HS, M22), (McL, M22), (Co2, M23), (Co3, M23), and the three Fischer actions with stabilizers 2·PSU₆(2), 2·Fi22, and Fi23 in Fi22, Fi23, and Fi24′ respectively.",
    "why": "One inexpensive calculation covers eleven actions without constructing any cosets. The M11 case supplies a check: the missed classes 4A, 8A, and 8B each have size 990, giving δ = 2970/7920 = 3/8.",
    "compute": "For each actual embedding H < G, take its stored class fusion. A G-class fixes a coset exactly when it occurs in the fusion image. Sum the sizes of the omitted classes to get D. Equivalently, use the zero columns of the coset permutation character, checking its degree is [G:H].",
    "progress_signal": "A pair (G,H), its omitted class labels and sizes, and 325D < 89|G| constitute a certificate. Eleven nonnegative comparisons close this sweep, not the general question."
  },
  {
    "idea": "Test ²F₄(8) on the lines of the Ree–Tits octagon, then extend the same computation to q = 2^(2m+1), m ≥ 1.",
    "why": "This is the continuation of the degree-2925 Tits-group action attaining 89/325 at q = 2. Use the parabolic P with [P:B] = q+1. There is no need to test marked lines separately: every derangement on lines also deranges marked lines.",
    "compute": "Form π = Ind_P^G(1) from Malle’s five principal-series rows: the trivial Weyl label, the nontrivial linear label trivial on the reflection for P, and the three two-dimensional labels. Check π(1) = (q²+1)(q³+1)(q⁶+1). For each class family split by its specialized row sum and centralizer order, record its multiplicity M and centralizer order c. Then δ = Σ M/c over precisely the zero sums, including mixed classes.",
    "progress_signal": "Report the zero-family sum A/B at q = 8; only 325A < 89B refutes the bound. If it is above, reuse the generic rows with q = 2u², testing exceptional zeros and the sign at admissible u = 2^m."
  },
  {
    "idea": "Search Grassmann actions: PSLₙ(q) on planes for even q, and PSL₃ₘ(4) on k-spaces for 1 ≤ k ≤ ⌊3m/2⌋. Test their overlap only once; (n,q,k) = (6,4,2) is a first shared target.",
    "why": "The (3,4,1) seed and its dual give δ = 2/7, just 27/2275 above the bound. Prioritize gcd(n,q−1) > 1, where conditioning on determinant one can matter. Ordered decompositions need no separate search: forgetting the complement can only decrease the derangement proportion.",
    "compute": "Use a rational-canonical-form dynamic program. For each nonzero-root irreducible of degree d and root norm a, multiplicity s adds dimension ds, determinant factor a^s, and attainable invariant dimensions 0,d,…,ds. Its mass is Q^(s(s−1)/2)/∏_{i=1}^s(Q^i−1), Q = q^d. Group polynomials by (d,a), truncate at n, and merge equal dimension, determinant, and subset-sum states. For planes the test simplifies: reject a quadratic factor or two linear factors counted with multiplicity.",
    "progress_signal": "At dimension n, multiply the determinant-one mass with k unattainable by q−1. This is δ for the simple quotient because scalars fix every subspace. Recover 2/7 at the seed; retain a new triple only if its exact fraction A/B satisfies 325A < 89B."
  },
  {
    "idea": "Sieve A₃ₘ on partitions into three equal blocks by long cycles before enumerating cycle types.",
    "why": "This branch has a finite cutoff. A cycle of length j lying over an orbit of t blocks must have t dividing j and j ≤ tm. The resulting disjoint long-cycle events give δ ≥ 11/36 − 5/(3m) > 89/325 for m ≥ 54; m = 2 already gives 23/45.",
    "compute": "For 3 ≤ m ≤ 53, first sum 1/j over 3m/2 < j ≤ 2m with gcd(j,6) = 1 and over 2m < j ≤ 3m−2 with 3 not dividing j. Add 2/(3m−1) when m is even. For any survivor, an even cycle type fixes a partition exactly when its parts split into three sums of m, some parts sum to m with all remaining parts even, or every part is divisible by 3.",
    "progress_signal": "Discard a parameter as soon as the long-cycle sum reaches 89/325. Otherwise sum the sizes of the even types failing all three tests to get D; the exact counterexample test is 650D < 89(3m)!."
  },
  {
    "idea": "Search Aₙ on partitions into two unequal blocks, restricting to 2 ≤ k < n/2 and 325k < 89n.",
    "why": "The smaller block is unique, so fixing a partition means fixing a k-subset. Cycles longer than n−k alone give δ ≥ k/n, which explains the cutoff. The equal-block case is already excluded: odd cycles longer than n/2 give δ > 1/3 even when block exchange is allowed.",
    "compute": "Process cycles through the least unused letter. With r letters left, a length-j cycle has (r−1)!/(r−j)! choices. Track parity and the set S of attainable sums up to k, updating S to S ∪ (S+j) and truncating at k. Initialize S = {0}; count only even completions with k absent.",
    "progress_signal": "The resulting integer D counts derangements, not cycle types. Report (n,k), D, and 650D < 89n! for a violation. Unlike the three-block search, the stated cutoff leaves infinitely many parameters."
  }
]
