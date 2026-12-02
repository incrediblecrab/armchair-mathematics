[
  {
    "idea": "Test ³D₄(2) on the 819 points and, separately, the 2457 lines of its triality hexagon.",
    "why": "Both stabilizers miss every element of order 13. The Sylow 13-normalizer is 13:4, so these elements contribute exactly 12/52 = 3/13 to each derangement proportion. This leaves a budget of only 14/325, but the two stabilizers need not miss the same additional classes.",
    "compute": "Use the degree-819 permutation representation. Join points in the length-18 suborbit; the lines are the triangles of this graph. For each group class representative, count fixed vertices and setwise-fixed triangles separately. For each action sum 1/|C_G(g)| over the representatives with zero fixed objects.",
    "progress_signal": "Recover 2457 triangles and an order-13 contribution of 3/13 in both actions. A list of the remaining zero-fixed classes and their centralizer orders certifies a counterexample exactly when their reciprocal sum is strictly below 14/325."
  },
  {
    "idea": "Test Ω₈⁺(2)/A₉ using the deleted permutation module, where a fixed point is an invariant nine-element set rather than a fixed vector.",
    "why": "This A₉ meets every prime divisor of the ambient group and contains elements of orders 9 and 15. A permutation can stabilize the nine-element set while fixing none of its members, so the fixed-line calculations do not settle this action.",
    "compute": "On the even-weight subspace of F₂⁹ take Q(v) = wt(v)/2 mod 2 and X = {1+e_i : 1 ≤ i ≤ 9}, with 1 the all-ones vector. Its stabilizer in G = Ω₈⁺(2) is H = A₉. Generate the orbit of X. For one h from each H-class compute f(h), the number of orbit sets it stabilizes. The exact nonderangement proportion is S = Σ |hᴴ|/(|H| f(h)): weighting each fixed-set incidence by 1/f(h) counts each nonderangement once.",
    "progress_signal": "The orbit and f(identity) must both have size 960. The short table of H-class sizes and fixed-set counts gives δ = 1−S directly, without an ambiguous A₉-to-G class fusion. The strict test is 325S > 236."
  },
  {
    "idea": "Test PSUₙ(2) on unordered orthogonal frames of nonsingular lines for 4 ≤ n ≤ 12.",
    "why": "A unitary element can cycle the lines of a frame without fixing any one of them. The monomial stabilizer therefore tests a different mechanism from the nonsingular-line action, and its conjugacy coverage can be computed without enumerating frames.",
    "compute": "Enumerate colored partitions with parts (l,z), where l is a permutation-cycle length and z ∈ F₄× is the product of its scalar entries. Require Σl = n and ∏z = 1. Each cycle contributes the companion block of tˡ−z; retain repeated factors and deduplicate by elementary divisors, which determine conjugacy in the full unitary isometry group U. Sum S = 3Σ 1/|C_U(h)| over the distinct resulting types using unitary centralizer orders.",
    "progress_signal": "The frame stabilizer realizes all three determinants, so SU is transitive on frames and S is its exact covered proportion even when 3 divides n. Central scalars fix every frame. Report the first n with 325S > 236 and its weighted type list, or the exact minimum of 1−S over the tested dimensions."
  }
]
