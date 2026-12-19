[
  {
    "idea": "Test O′N, Ly and Th acting by conjugation on their involutions.",
    "why": "These are untested sporadic actions with the cheapest exact test: each group has one involution class, so an element fixes a point if and only if its centralizer has even order.",
    "compute": "From each ambient GAP character table, select every class with odd centralizer order and sum its class size to obtain D. No subgroup table, fusion or coset construction is needed.",
    "progress_signal": "One table pass per group gives the complete missed-class list and the integer 325D−89|G|. A negative value certifies a counterexample."
  },
  {
    "idea": "Test the Baby Monster and Monster on each of their ATLAS involution classes 2A and 2B separately.",
    "why": "Four untested sporadic actions can be screened from ambient power maps. Unlike the preceding case, an even centralizer need not contain the specified involution type.",
    "compute": "For an odd-order class K of order m, it fixes a point of type T exactly when some order-2m class L satisfies L^m=T and L^(m+1)=K. For each surviving action, take the complement of the image of the verified inclusion fusion C_G(t)→G, t in T, and sum the missed class sizes.",
    "progress_signal": "Missed odd-order mass at least 89/325 excludes an action immediately. Below that, require the complete embedding-specific missed list; do not pool possible fusions."
  },
  {
    "idea": "Test ³D₄(q) on its unique involution class for all odd prime powers q, starting at q=3.",
    "why": "Centralizer parity decides every class without fusion. At q=3 the order-73 classes contribute exactly 18/73, leaving only 647/23725 to reach the bound, but that contribution alone does not decide the action.",
    "compute": "Use the Deriziotis–Michler class rows with multiplicities mᵢ and centralizer orders cᵢ. Check that Σmᵢ/cᵢ=1, then sum mᵢ/cᵢ over odd cᵢ, including mixed and unipotent rows. On each table congruence branch, clear positive denominators and test the resulting polynomial sign.",
    "progress_signal": "The complete odd-centralizer row sum decides q=3 first. The same calculation covers characteristic 3 and the other odd characteristics without separate searches."
  },
  {
    "idea": "Test PSp₆(q) on nondegenerate symplectic planes for odd q.",
    "why": "The regular semisimple Weyl model gives 1/3, but the finite-field correction is accessible: only degree three in half-dimension is needed for the entire family.",
    "compute": "In the symplectic cycle index, replace each relevant primary factor A by its no-plane factor B. For split reciprocal pairs and self-reciprocal quadratics, forbid a Jordan part 1; at eigenvalues ±1, forbid parts 1 and 2. Weight partitions by reciprocal primary centralizer orders. Extract [x³] of the product of B/A over these factors divided by 1−x.",
    "progress_signal": "The coefficient is the full δ(q), unchanged by quotienting by the center. A rational-function sign test against 89/325 can settle every odd q."
  },
  {
    "idea": "Test A₃ₘ on partitions into exactly three unordered blocks of size m, for 4≤m≤19.",
    "why": "This is not the logged action on blocks of size three. A permutation rotating the blocks need not fix an m-subset, so the subset bound alone does not exclude it.",
    "compute": "Enumerate even cycle types of 3m. A type fixes a partition exactly when its lengths pack into three sums of m, or a submultiset of sum m leaves only even lengths, or every length is divisible by 3. Use subset-sum dynamic programming and add (3m)!/∏ⱼ(j^aⱼ aⱼ!) for each type failing all three tests.",
    "progress_signal": "Compare 325D with 89(3m)!/2. For m≥20 the block-rotation mass [xᵐ]((1−x)^(−1/3)+(1+x)^(1/3)) is below 1/17, giving δ≥1/3−1/17>89/325."
  },
  {
    "idea": "Test F₄(q)/Spin₉(q) for q=3, 5, 7, 9, 11, 13, 17, 19, 23.",
    "why": "These nine odd fields subsume the characteristic-3 proposals. Weyl twists cycling the three B₄ involutions have weight 1/3. Their twelve short-root pairs have at most four orbits; avoiding the corresponding kernels gives δ≥(1−4/(q−1))/3, enough for q≥25.",
    "compute": "For each Weyl class w, invert the lattice indices [X:(qw−I)X+ℤS] to count torus elements with exact vanishing root set R. In the corresponding rational semisimple centralizer K, sum 1/|C_K(u)| over unipotent classes whose centralizer contains no involution of adjoint rank rank(Ad(t)−I)=16. Multiply by the torus-element count, divide by |C_W(w)| and sum over w,R.",
    "progress_signal": "Start with q=3. The rank test distinguishes B₄ from the other involution type; the resulting sum includes mixed elements and can certify a strict hit, unlike the regular-torus mass alone."
  },
  {
    "idea": "Test PSU₇(q) on nonsingular Hermitian lines for q=2ᶠ, f≥2.",
    "why": "Fixed dimension makes this cheaper than a growing-rank unitary search. Since 7 does not divide q+1, scalar multiplication identifies the full-unitary and special-unitary proportions for this action.",
    "compute": "Let A(t) sum scalar-primary unitary partition weights through degree seven, and B(t) retain only partitions with no part 1. A nonsingular eigenline exists exactly when some norm-one eigenvalue has a singleton block. Thus δ(q)=[t⁷](B(t)/A(t))^(q+1)/(1−t), with coefficient extraction applied to the entire quotient.",
    "progress_signal": "Evaluate at q=4, then clear denominators in the degree-seven coefficient to test all powers of two. Prime-order derangements alone do not measure this action."
  },
  {
    "idea": "Test PSU₃ₘ(2) on nondegenerate Hermitian planes, starting with m=2.",
    "why": "The logged line actions do not detect a nondegenerate plane supported by a size-2 Jordan block. Here the determinant-one restriction matters because 3 divides the dimension.",
    "compute": "Track determinant modulo 3 in the unitary cycle index. For the three scalar eigenvalues, forbid parts 2 and allow at most one part 1 in total: these are exactly the types missing every nondegenerate plane. Keep all other primary factors unrestricted. Extract degree 3m and determinant one, then multiply the mass by 3 to condition on SU.",
    "progress_signal": "The first output is an exact count for the degree-59,136 action of PSU₆(2). Each further coefficient decides a specific m; a finite scan does not exclude the whole family."
  },
  {
    "idea": "Test PSL_d(q) on 2-spaces for odd q, d≡4 mod 8 and gcd(d,q−1)=2, skipping the settled pair (4,3).",
    "why": "The determinant correction lowers δ relative to GL in these dimensions, and the logged q=2 plane result does not apply. This ranks lower because (4,3) already gives 33/65, well above target.",
    "compute": "Put F_Q(t)=Σⱼ(−1)ʲtʲ/∏ᵢ₌₁ʲ(Qⁱ−1). Extract the degree-d coefficient of (1+t)F_q(t)^(q−1)F_(q²)(t²)^(q(q−1)/2)/(1−t) + F_(q⁴)(t⁴)^((q²−1)/4). The second term is the quadratic determinant-character correction.",
    "progress_signal": "The truncated coefficient gives exact δ for each pair without constructing a Grassmannian. Try (4,7) and (12,3); report a hit only with D=|PSL_d(q)|δ and 325D<89|G|."
  },
  {
    "idea": "Test split simple E₆(q) on the minuscule parabolic cosets G/P₁ for q≡1 mod 3, omitting previously tabulated parameters.",
    "why": "This includes q=4ᵐ and is not uniformly excluded by the finite parabolic scan. It ranks last because the logged E₆(2) result is well above target and the rank-six root-subsystem computation is comparatively expensive.",
    "compute": "Use the simply connected weight lattice; the center fixes all cosets. For each Weyl class w, invert torus lattice indices to count elements with exact vanishing root set R. Count a stratum as missed exactly when w stabilizes no W(R)-orbit on the 27 weights. Sum the missed torus fractions with weights 1/|C_W(w)|; a stable orbit yields a rational parabolic containing the semisimple part and, after conjugation in its centralizer, the commuting unipotent part.",
    "progress_signal": "An exact weighted sum decides each new q. For a family-wide result, separate lattice-torsion congruence branches before comparing the resulting rational functions with 89/325."
  }
]
