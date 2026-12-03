[
  {
    "idea": "Characterize collapse by one uniform finite-budget bound.",
    "why": "This gives an exact target for `answer_notP` without choosing a complete family or relying on the unverified specialization proof.",
    "compute": "Let B_k(m,s) mean that every verifier with at most m gates, total degree at most m, and at most m variables including witnesses has a Boolean sum computable in s gates. Prove VP k = VNP k iff some a satisfies B_k(m,m^a+a) for every m. For the diagonal direction, use the enumeration bound 1+2^m(m+1) to choose each failing exponent large enough that its counterexample must occur beyond all previously used indices.",
    "progress_signal": "A Lean equivalence with one exponent independent of the verifier. For fixed m,s, the next check is to encode B as a first-order ring sentence: transfer to characteristic zero may use different infinite sets of primes for different m, but not different exponents."
  },
  {
    "idea": "Turn verifier constants into free parameters without allowing exponential degree growth.",
    "why": "This could make the prime-field witness criterion necessary as well as sufficient for P, without formalizing VNP-completeness.",
    "compute": "For gate t use a fresh parameter Z_t as its degree-zero layer. Compute layers H[t,j] for 1 ≤ j ≤ d by truncated addition and convolution, using predecessor parameters for the zero-degree factors. Prove by gate induction that substituting Z_t := constantCoeff(ℓ_t) recovers each original homogeneous layer and that totalDegree H[t,j] ≤ (t+1)j, counting parameters.",
    "progress_signal": "A lift using O(s(d+1)^2) gates whose Boolean sum specializes to the original family. Small circuits for the lifted sum over the closure would then specialize back without increasing size. Before claiming the criterion as an equivalence, restore the omitted specialization dependencies and obtain a clean build and axiom audit."
  },
  {
    "idea": "Make directed Hamiltonian path a two-way test by projecting rooted cycles from paths.",
    "why": "The first reduction is short and characteristic-independent. The expensive remaining step is identifiable: directed Hamiltonian-cycle VNP-completeness under the exact `Computes` convention.",
    "compute": "For m ≥ 2, split vertex 0 into a source and a sink. Retain internal edges, map source→j to x₀ⱼ and j→sink to xⱼ₀, and zero all other edges. Prove over ℤ that cutting and rejoining at 0 bijects rooted cycles with surviving paths on m+1 vertices.",
    "progress_signal": "An exact polynomial projection with no factor of m and no division. Only after completeness and specialization are checked would path membership in VP over some prime-field closure be equivalent to `¬ P`."
  },
  {
    "idea": "Descend circuits through finite extensions by computing all coefficient coordinates together.",
    "why": "This targets an exact finite-extension collapse equivalence and supplies the descent needed for characteristic-two witness packing. It does not assume that specialization produces extensions of polynomially bounded degree.",
    "compute": "Start with F₄/F₂ in the basis 1,ω where ω²=ω+1. A product has coordinates ac+bd and ad+bc+bd, costing four shared products and three additions. Prove a 7s-gate simulation and that coordinates commute with Boolean summation; then generalize using the multiplication table of a degree-d extension.",
    "progress_signal": "An O((s+1)(d+1)^3) simulation and a proof that VP = VNP over E iff VP = VNP over F for fixed finite E/F. The gate bound, unlike the collapse equivalence, can also be applied index by index when d varies."
  },
  {
    "idea": "Transfer fixed path-circuit budgets across characteristics using integer coefficient certificates.",
    "why": "This can turn infinitely many positive-characteristic exclusions at the same vertex count and budget into one characteristic-zero exclusion. It does not transfer an asymptotic lower bound with those parameters varying freely.",
    "compute": "Fix the wiring and output gate, parameterize constant gates by c, and take every coefficient of output(c)−path_m as an equation E_j. Check that an identity ∑ A_j E_j = D excludes the wiring wherever D is nonzero. Start at m=3, s=10: connecting six essential edge inputs requires five binary gates, so every wiring misses an edge and has a coefficient equation −1=0.",
    "progress_signal": "For fixed m,s, prove feasibility over ℚ̄ iff feasibility over infinitely many algebraic closures of prime fields, equivalently all but finitely many. Clear Nullstellensatz denominators for infeasible wirings and reduce a number-field solution away from its denominators for a feasible one."
  },
  {
    "idea": "Express the path polynomial as one squarefree coefficient of a walk verifier with only m witness bits.",
    "why": "This improves the reported m²-bit permutation verifier and isolates the same extraction problem in every characteristic. The circuit bound is for the verifier, not for its extracted coefficient.",
    "compute": "Set W₁(j)=yⱼ, Wₜ₊₁(j)=yⱼ∑ᵢWₜ(i)xᵢⱼ, and W=∑ⱼWₘ(j). Prove over ℤ that [y₁⋯yₘ]W equals both path_m and ∑_S(−1)^(m−|S|)W(x,1_S). Toggle a missed vertex to cancel a nonspanning walk; a spanning walk has exactly m visits and contributes once.",
    "progress_signal": "A polynomial-size verifier using the Boolean weight ∏ᵢ(2yᵢ−1), with a proof that maps to every field. The same walk argument applies to rooted cycles by marking only the interior visits."
  },
  {
    "idea": "Pack characteristic-two witnesses into one finite-field element and isolate one remainder coefficient.",
    "why": "This gives a precise extractor that would suffice for collapse over F₂. The packing is inexpensive; computing the coefficient without constructing an exponential-size remainder is the unresolved step.",
    "compute": "For r>0 and q=2^r, first prove for h ∈ F_q[x][T] that ∑_{t∈F_q}h(t) equals [T^(q−1)](h mod (T^q−T)). On reduced monomials the constant sums to zero, degrees 1 through q−2 sum to zero, and degree q−1 sums to one. Then substitute trace-dual coordinates Tr(βᵢT) for the verifier bits.",
    "progress_signal": "A checked identity for arbitrary verifiers using O(r²) extra substitution gates. To reach `answer_notP`, the extracted coefficient must have circuits polynomial in verifier size, degree, and r—not in q—after which degree-r coordinate descent applies."
  }
]
