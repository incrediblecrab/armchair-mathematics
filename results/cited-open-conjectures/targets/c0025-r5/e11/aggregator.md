[
  {
    "idea": "Test J₂/PSU₃(3) on 100 points first; skip the preceding 416-point Suzuki-graph action.",
    "why": "This is the cheapest unresolved class test. The 416-point action G₂(4)/J₂ is already excluded: J₂ misses both order-13 classes and at least two of the four order-15 classes, giving δ ≥ 2/13 + 2/15 > 89/325.",
    "compute": "For adjacent Suzuki-graph vertices v,w, take J₂ = Suz_v ∩ Suz_w acting on the 100 common neighbors. For one representative of each J₂-class, count fixed common neighbors and sum the sizes of the zero-fixed-point classes to get D.",
    "progress_signal": "The missing class labels and the integer 325D−89|J₂| settle this action without any ambiguous subgroup fusion. Only a negative integer is a counterexample."
  },
  {
    "idea": "Test Sp₈(2)/(Sp₄(4):2) at degree 24,192 before increasing the dimension.",
    "why": "The binary linear extension-field exclusion does not transfer: a symplectic generalized 1-eigenspace already has even dimension. The small parameter has only 81 parent classes.",
    "compute": "For binary symplectic form matrix B and each class representative g, test whether X²+X+I=0, BX is alternating, and gXg⁻¹=X+εI, separately for ε=0,1. The pairs {X,X+I} are the compatible scalar fields; ε=1 detects exchange of their generators. Sum the class sizes for which neither system is soluble.",
    "progress_signal": "An exact D at m=2 gives the sign of 325D−89·47377612800. The same test applies to Sp₁₂(2)/(Sp₆(4):2) if the first result is close."
  },
  {
    "idea": "Test both quadratic-refinement actions of Sp₆(4), of degrees 2080 and 2016, then Sp₈(4).",
    "why": "Neither the binary symplectic result nor the G₂(4) result bounds this intermediate group's average. A single calculation on the opposite-type orthogonal group suffices for each sign.",
    "compute": "For target sign ε, choose an opposite-sign form Q and put H=O(Q). For each H-class representative h let F=ker(h−I) over F₄. Sum 1/(|C_H(h)|·4^dim F) over classes with Q identically zero on F. Every symplectic element fixes a refinement; the selected elements fix exactly 4^dim F opposite-sign refinements and no target-sign refinement.",
    "progress_signal": "Reproduce the m=2 minus-target control 23063/57600, then report two separate exact fractions at m=3. Averaging the signs would not test either action."
  },
  {
    "idea": "Test PSU₉(2) and PSU₁₂(2) on nonsingular lines.",
    "why": "These are not the previously screened plane or isotropic-line actions. Since 3 divides the dimension, scalar multiplication cannot correct the determinant. The n=6 control is above the bound, so this ranks below the smaller unresolved actions.",
    "compute": "Enumerate full unitary classes by eigenvalue orbits under a↦a⁻² and their Jordan partitions. Retain determinant-one classes with no part of size one at any of the three scalar eigenvalues. Sum 3/|C_U(g)| over retained classes: this counts exactly the elements with no nonsingular eigenline, including the correct total mass of split SU-classes.",
    "progress_signal": "Recover δ=1764737/3870720 at n=6 before comparing the n=9 and n=12 sums with 89/325."
  },
  {
    "idea": "Screen the affine and projective geometry stabilizers in alternating groups together, starting at d=6 rather than d=5.",
    "why": "Both d=5 proposals already have a cheap exclusion. On either 31 or 32 letters, cycles of lengths 17,19,22,23,25,26 are mutually exclusive and impossible in either stabilizer: the required prime factors 17,19,11,23,13 or the factor 25 are absent. Their total mass is 1/17+1/19+1/22+1/23+1/25+1/26 > 89/325.",
    "compute": "For N=2^d−1 or 2^d, first sum 1/k over impossible cycle lengths N/2<k≤N−2; the parity restriction does not change these masses. Only if that fails, enumerate binary rational canonical representatives, adding translations modulo (I−A)V in the affine case. Recover cycle types from fixed points of powers and track relabeling parity for split A_N-classes.",
    "progress_signal": "A long-cycle sum above the bound eliminates a parameter immediately. Otherwise the sizes of the distinct missed alternating classes give exact D; hitting one half of a split type does not hit both."
  },
  {
    "idea": "Close the repeated ²E₆(2)/F₄(2) proposals with a torus certificate rather than computing outer-involution fusions.",
    "why": "Twisting removes the primes 31 and 73 but replaces them with 11 and 19. This gives a new family exclusion, not merely a failed search at q=2.",
    "compute": "For ²E₆(q), take primitive primes p,r at indices 10,18; for split E₆(q), use indices 5,9. Neither divides |F₄(q)|. The disjoint torus types have total Weyl weights 1/5 and 1/9. If pᵃ,rᵇ are the respective prime parts, their guaranteed derangement mass is (1−p⁻ᵃ)/5+(1−r⁻ᵇ)/9. The central quotient removes neither prime.",
    "progress_signal": "The mass is at least 2/11+2/19=60/209, attained by this subset at twisted q=2. Since 325·60−89·209=899>0, no full δ or mixed-class fusion is needed for either family."
  },
  {
    "idea": "Exclude the nonsplit E₆-type order-three subgroup normalizer in E₇(2) by reflecting the logged torus screen.",
    "why": "The nonsplit stabilizer gains 11 and 19 but loses 31 and 73; it still misses 43 and 127. Testing inversion of individual order-three generators is therefore unnecessary.",
    "compute": "Pair Weyl elements w and −w. This interchanges cyclotomic indices 10 and 5, 18 and 9, and 14 and 7, preserving Weyl weights. Thus the logged prime screen transfers with 11,19 replaced by 31,73 and the 43,127 terms interchanged. The four torus families are disjoint by rank.",
    "progress_signal": "The guaranteed mass is 3/31+4/73+3/43+9/127, larger than the logged 324342/1141349 and hence larger than 89/325. This excludes the normalizer, not just the centralizer."
  },
  {
    "idea": "Exclude Sp₆(q)/G₂(q) for even q≥4 before enumerating spin-module classes at q=8.",
    "why": "The two disjoint torus contributions at q=4 extend uniformly. The second obstruction concerns composite orders, so a missing-prime screen alone understates it.",
    "compute": "The negative 2-cycle in the symplectic Weyl group supplies mass (1−1/(q²+1))/4: every nonidentity component there has an order factor absent from G₂(q). In the negative 3-cycle torus of order ab=q³+1, put a=q+1 and b=q²−q+1. By the G₂ torus orders, an odd order dividing ab that occurs in G₂(q) must divide a or b. This adds disjoint mass (1−1/a−1/b+gcd(a,b)/(ab))/6.",
    "progress_signal": "At q=4 the sum is 396/1105. For all q≥4, even dropping the positive gcd term gives at least 4/17+(1−1/5−1/13)/6 > 89/325."
  },
  {
    "idea": "Use long eigenvalue orbits to exclude unordered equal nondegenerate unitary summands, alongside the binary complementary-summand exclusion.",
    "why": "A long orbit rules out both preserving and exchanging the halves. This avoids separate stabilizer enumerations at unitary half-dimensions 3 and 4.",
    "compute": "In SU₂ₘ(2), take m<d<2m. An exact-length-d orbit under a↦a⁻² occupies a nondegenerate primary component of dimension d and occurs only once, so it fits in neither half. An exchanger has square characteristic polynomial in characteristic two, also impossible. If L_d counts exact-length-d elements among the (2^d−(−1)^d)-th roots of unity, this event has mass L_d/[d(2^d−(−1)^d)]; the nonempty complement balances the determinant. Different d are disjoint. In GL₂ₘ(2) use the analogous long irreducible factors.",
    "progress_signal": "For unitary d≥4 at least 3/4 of the roots have exact length d: check d=4,5,6 directly, then bound shorter orbits by Σ_{i≤⌊d/2⌋}(2^i+1). The resulting mass for m≥3 is at least 3(m−1)/[4(2m−1)] ≥ 3/10. The binary long-factor sum exceeds 3/8 for m≥2."
  },
  {
    "idea": "Exclude PSU₆(2) on unordered complementary maximal isotropic 3-spaces by orders in the determinant-one cover.",
    "why": "This stabilizer differs from the orthogonal-summand stabilizer. Its full preimage SL₃(4):2, including exchangers, has neither order 11 nor order 9: the odd torus exponents of SL₃(4) divide 3,15,21.",
    "compute": "In SU₆(2), a unitary length-five torus cycle supplies order divisible by 11 with mass (1−1/11)/5=2/11. A length-three cycle has scalar group of order 9, with 2/3 of its elements of order 9. Counting marked such cycles gives (1/3)(2/3)=2/9; subtract 1/27 for double counting, since cycle type (3,3) has weight 1/18 and determinant one forces both components to have order 9 or neither. These contributions are disjoint from the length-five contribution.",
    "progress_signal": "The guaranteed mass is 2/11+5/27 > 89/325. Working with the full stabilizer preimage makes this a certificate for the projective action even if quotienting changes an individual element's order. None of these exclusions proves the universal bound."
  }
]
