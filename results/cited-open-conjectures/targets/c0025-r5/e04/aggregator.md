[
  {
    "idea": "Test Co₁ on the three nonzero Leech-lattice residue types, with stabilizers Co₂, Co₃, and 2¹¹:M₂₄.",
    "why": "Three class-fusion lookups can settle three maximal actions. The logged Co₂ and Co₃ exclusions concern different acting groups. No proposal currently supplies a counterexample.",
    "compute": "For each stabilizer H, take the complement Z of its class-fusion image in Co₁ and sum the parent class sizes D = Σ_{C∈Z}|C|. If the third fusion is unavailable, its fixed-point count on g is 2^dim ker(g−I) − 1 − π₂(g) − π₃(g) on the binary Leech module, where π₂ and π₃ are the other two coset characters.",
    "progress_signal": "Publish the ATLAS labels in each Z, its D, and 325D−89|Co₁|. Only a strictly negative integer certifies a counterexample."
  },
  {
    "idea": "Test split E₆(q) on its end-node parabolic P₁, starting at q=2 and degree 139503.",
    "why": "This is the strongest untested small-field exceptional proposal. The 27-weight Weyl action has derangement fraction 371/810, but a singular torus element can fix a parabolic even when its torus type fixes no weight. The regular-element lower bound (371/810)(1−72/(q−1)) excludes q≥256, leaving only f=1,…,7 in characteristic two.",
    "compute": "Work in the simply connected cover. At q=2 enumerate each Weyl-class torus T_w directly: it has at most 3⁶ elements. For t∈T_w let R be its vanishing roots. Count t in N_w exactly when w fixes no W(R)-orbit on the 27 weights. This includes mixed elements: on a rational fixed component, the centralizer parabolic contains a Sylow subgroup in the defining characteristic. Then δ=Σ_[w] N_w/(|C_W(w)|·|T_w|). For larger q, count the same strata by descending subtraction of Smith indices [X:((qw⁻¹−I)X+ℤR)] on the weight lattice X.",
    "progress_signal": "At q=2 the order-9 Weyl class should contribute 8/73. Report all N_w and compute D using the simple quotient's order; the center does not change δ."
  },
  {
    "idea": "Test Sp(2m,2) on minus-type quadratic refinements, starting at m=3 and including m=17.",
    "why": "The logged plus-type bound does not transfer to the minus orbit. At m=17 the prime-order derangements have only one possible order, but the full proportion can be computed without enumerating the symplectic group.",
    "compute": "Fix a minus form Q and put H=O(Q). For h∈H let T=ker(h−I) and let z(T) count its Q-zeros, including 0. Exactly z(T) minus forms are fixed, so δ=1−E_H[1/z(T)]. Use H-class representatives at small ranks. At larger ranks solve Σ_T N(S,T)p_T=1/|O(S)| in descending dimension, where N(S,T) counts subspaces of quadratic type S in T and p_T is the probability of fixed-space type T. Witt extension gives the right-hand side; the diagonal is one.",
    "progress_signal": "Match the type sum to a direct class calculation at m=3, then report the full rational δ and integer margin at m=17, not just its prime-order contribution."
  },
  {
    "idea": "Test PSUₙ(2) on nonsingular lines for prime n≥7, with n=11 the first priority.",
    "why": "At n=11 the odd prime-power derangement mass is only 62/683. Mixed orders are the unresolved part, and a short exact coefficient calculation counts them all.",
    "compute": "For a partition λ with part multiplicities m_j put c(λ)=2^(Σᵢ(λ′ᵢ)²)∏ⱼ∏_{k=1}^{m_j}(1−(−2)^(−k)). Form A(z)=Σ_λ z^|λ|/c(λ) and restrict to m₁=0 for B(z). A scalar eigenspace contains a nonsingular line exactly when its partition has a singleton block. Replacing the local factor at each of the three scalars gives δ=[zⁿ](B/A)³/(1−z). Truncate at degree n; scalars act trivially and 3∤n.",
    "progress_signal": "Recover δ₅=5593/12672 as a control, then extract degrees 7 and 11. For a reduced result a/b, test 325a−89b exactly."
  },
  {
    "idea": "Test PSU₃ₘ(2) on totally isotropic lines, starting with the unresolved dimension n=9.",
    "why": "This is distinct from the nonsingular-line action: a repeated scalar eigenvalue forces an isotropic eigenline. The determinant-one constraint matters in these dimensions. The first simple case n=6 is already positive.",
    "compute": "Work modulo x³−1, with x marking determinant. Set P(z)=Σpⱼzʲ, p₀=1, pⱼ=pⱼ₋₁·2^(j−1)/(2ʲ−(−1)ʲ), and T(z)=1+(1+x+x²)z/(3(1−z)). Restrict each scalar primary space to dimension zero or one and condition on determinant one: δ=3[zⁿx⁰] T(z)∏_{r=0}²(1+xʳz/3)/P(xʳz).",
    "progress_signal": "Recover δ₆=4453/10395 before extracting n=9,12,… . The computation takes O(n²) rational operations per truncation and counts all orders."
  },
  {
    "idea": "Close both extension-field normalizer proposals with one exact sieve: PSLᵣₘ(2)/ΓLₘ(2ʳ), r=2 or 3.",
    "why": "No parameter sweep is needed. If g fixes an unmarked field structure, gʳ is linear over that field. Its generalized 1-eigenspace must therefore have binary dimension divisible by r, even when g permutes the markings.",
    "compute": "Write n=rm and pⱼ=Pr_{GLⱼ(2)}(g−I invertible). Subspace inversion gives pⱼ=Σ_{i=0}ʲ(−1)ⁱ/∏_{k=1}ⁱ(2ᵏ−1), hence 2/7≤pⱼ≤1/3 for j≥2. For r=2, generalized dimension one has mass pₙ₋₁. For r=3 put bⱼ=Pr(g³−I invertible). Among elements with g−I invertible, the expected number of invariant planes with irreducible action, counting zero outside that event, is pⱼ₋₂/3. Thus bⱼ≥pⱼ−pⱼ₋₂/3≥11/63 for j≥4. By unique primary decomposition, generalized dimensions one and two have masses bₙ₋₁ and bₙ₋₂: every element of GL₁(2) or GL₂(2) has all eigenvalues of order dividing three.",
    "progress_signal": "These disjoint strata certify δ≥2/7 for r=2 and δ≥22/63 for r=3 throughout the proposed ranks. Both exceed 89/325, including the proposed cubic-field target m=5."
  },
  {
    "idea": "Close A₂ₘ on unordered complementary halves for every m≥3.",
    "why": "The logged subset exclusion alone does not descend to this quotient, but an independent cycle bound settles both complementary-pair proposals.",
    "compute": "An odd cycle of length j>m can neither fit in one half nor alternate between halves. These events are disjoint, with mass 1/j in A₂ₘ, doubled at j=2m−1. For r=⌈m/2⌉ their sum dominates the sum of the reciprocals of 2r+1,2r+3,…,4r−1; for odd m the doubled endpoint covers the missing last term. The r denominators have mean 3r.",
    "progress_signal": "The harmonic-mean bound gives δ≥1/3>89/325 uniformly. No cycle-type sweep remains."
  }
]
