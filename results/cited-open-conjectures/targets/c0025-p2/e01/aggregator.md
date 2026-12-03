[
  {
    "idea": "Test Ly and Th on their involutions using only ordinary character tables.",
    "why": "This is the cheapest unresolved search. Each group has one involution class, so g fixes an involution under conjugation exactly when its centralizer has even order. No subgroup fusion or permutation representation is needed.",
    "compute": "For each group, take one centralizer order c_i per conjugacy class from GAP's character table. Sum 1/c_i over precisely the odd c_i.",
    "progress_signal": "The same test gives 11521/21945 for J1, so skip it. For Ly or Th, the odd-centralizer class labels and their reciprocal sum a/b certify a counterexample exactly if 325a < 89b."
  },
  {
    "idea": "Test the three Fischer coset actions: Fi22/(2.PSU6(2)), Fi23/(2.Fi22), and Fi24'/Fi23.",
    "why": "Each action needs only one subgroup class fusion. Unlike the single-involution-class test, this detects the specified stabilizer exactly; in the last action the distinguished involutions lie outside the acting simple group.",
    "compute": "For the specified embedding H in G, take its stored GAP class fusion. Let Z be the G-classes absent from the fusion image. A coset is fixed exactly when the element is conjugate into H, so the derangement count is D = sum of the class sizes in Z.",
    "progress_signal": "Return the pair (G,H), the omitted class labels, D, and |G|. The decisive integer comparison is 325D < 89|G|."
  },
  {
    "idea": "Search PΩ⁺(2n,q), q even, on one family of maximal totally singular n-spaces; test (n,q) = (4,4) and (5,2) next.",
    "why": "This leaves a finite-rank dip worth testing, but not the whole proposed range: rank 3 is a PSL₄(q) projective action, and (4,2) is also above the bound. The two families of singular spaces must not be pooled.",
    "compute": "Sum the fixed proportion F by semisimple type. Allow a split 1-eigenspace of dimension 2r, distinct reciprocal pairs of degree d with multiplicity m, and self-reciprocal irreducibles of degree 2d only with even multiplicity m. Their rank costs are r, dm, dm; their centralizer factors are SO⁺(2r,q), GL_m(q^d), GU_m(q^d). For product C add b·|C|₂²/|C|, omitting empty factors. Here b=2 if r=0 and an occupied reciprocal pair has odd degree, and b=1 otherwise. This accounts for class splitting in the chosen family.",
    "progress_signal": "At (4,2) the six contributions to F are 4096/42525, 1/7, 1/15, 8/81, 64/1215, and 4/75. Thus δ=6937/14175, not a violation. At a new parameter, retain the type sum as the certificate if F > 236/325."
  },
  {
    "idea": "Close the repeated ²F₄(q) octagon-line proposal with a three-torus lower bound.",
    "why": "The Tits-group equality at q=2 motivates this action, but for every simple-group parameter q=2^(2m+1) ≥ 8, three torus types alone already force δ ≥ 6/19 > 89/325.",
    "compute": "Put A=q²−q+1 and B±=q²+q+1±(q+1)√(2q). In the Ree maximal-torus average their weights are 1/6, 1/12, 1/12, respectively (192, 96, 96 of the 1152 twisted Weyl elements). The line stabilizer has order q¹²(q²−1)(q−1). Since B+B−=q⁴−q²+1 is coprime to that order, every nonidentity element of either B torus has a prime divisor absent from the stabilizer. In the A torus only three elements escape this sieve: the only shared prime is 3 and A has 3-part exactly 3. The sieve depends only on the semisimple part, so torus averaging counts mixed elements too.",
    "progress_signal": "The exact lower bound is (1−3/A)/6 + (1−1/B−)/12 + (1−1/B+)/12. For q≥8, A≥57 and both B±≥37, so each parenthesis is at least 18/19. No full character-table sum or torus-intersection search is needed."
  },
  {
    "idea": "Close all PSL_d(q) projective point actions, including the determinant-constrained cases.",
    "why": "The family minimum is 2/7, attained at (d,q)=(3,2) and (3,4), and it exceeds 89/325.",
    "compute": "For d=2,3, no eigenline means irreducibility, so the norm-one torus gives δ=(T−gcd(d,q−1))/(dT), T=(q^d−1)/(q−1). For d≥4 and A uniform in SL_d(q), form P_A(t)=∏_a ∏_{0≤i<dim ker(A−aI)}(1−q^i t) over nonzero field elements a. P_A(1) is the derangement indicator. Its sum through degree three at t=1 is a lower bound: when an eigenline exists, that sum is the nonpositive cubic coefficient of P_A(t)/(1−t).",
    "progress_signal": "Averaging the cubic truncation by counting independent eigenframes gives (1−1/(q²+q+1))/3 ≥ 2/7 for d≥4. No further parameter sweep is warranted."
  },
  {
    "idea": "Close the natural A_n actions on k-subsets.",
    "why": "Fulman–Guralnick, Theorem 3.4, gives δ ≥ 1/3 for n≥5 and 1≤k≤n/2; complementation covers the remaining k<n. The simple group A₃ acts regularly in both cases.",
    "compute": "For an exact value, sum 2/∏_i(i^{m_i}m_i!) over even cycle types of size n for which [x^k]∏_i(1+x^i)^{m_i}=0. The coefficient vanishes exactly when no union of cycles is a k-subset.",
    "progress_signal": "The uniform margin is at least 1/3−89/325=58/975. This excludes the subset actions, not other alternating-group actions."
  }
]
