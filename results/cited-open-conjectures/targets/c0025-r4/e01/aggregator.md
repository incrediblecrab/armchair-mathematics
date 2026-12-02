[
  {
    "idea": "Screen seven sporadic coset actions by class fusion: (HS,M22), (McL,M22), (Co2,M23), (Co3,M23), (Fi22,2.U6(2)), (Fi23,2.Fi22), and (Fi24′,Fi23).",
    "why": "This is the cheapest exact screen: one character-table calculation per embedding, independent of the permutation degree. The Mathieu stabilizers contain every prime divisor of the ambient group; the Fischer stabilizers capture elements centralizing a distinguished 3-transposition. Neither observation alone decides the proportion.",
    "compute": "For each embedding H<G, take its stored GAP class fusion f. Let J be the G-classes absent from the image of f and D the sum of their sizes. An element fixes an H-coset exactly when it is conjugate into H, so δ=D/|G|. If using the coset permutation character instead, J is its zero set.",
    "progress_signal": "Record (G,H), the omitted class labels and sizes, and 325D−89|G|. A negative integer certifies a counterexample; a nonnegative one closes that action."
  },
  {
    "idea": "Test the line-parabolic action of ²F₄(q) at q=8, then q=32 if needed.",
    "why": "This is the first new parameter in the geometry giving equality for ²F₄(2)′. Test the maximal parabolic P, not its proposed torus-normalizer refinement H: every derangement on G/P also deranges G/H, so the refinement cannot be the first witness.",
    "compute": "Specialize the generic unipotent character table. For the reflection s with [P:B]=q+1 and the other reflection t of I₂(8), sum the five principal-series rows labelled by the trivial character, the linear character (s,t)↦(+1,−1), and the three two-dimensional characters. This gives π=Ind_P^G(1). Check π(1)=(q²+1)(q³+1)(q⁶+1) to distinguish the two parabolics. Sum 1/|C_G(g)| over the classes where π(g)=0, counting each specialized class with its multiplicity.",
    "progress_signal": "Report q, the zero classes and their weights, and the resulting fraction A/B. Only 325A<89B is a violation; equality for the derived group at q=2 is not."
  },
  {
    "idea": "Test Sp(2n,2) on plus-type quadratic refinements, starting at n=4.",
    "why": "Every symplectic element fixes some quadratic refinement, so a derangement here must fix exclusively minus-type refinements. The n=3 value, 3355/10368, is above the bound but leaves higher ranks undecided.",
    "compute": "Fix a minus-type form Q and take matrix class representatives h of H=O(Q). Put E=ker(h−I). The refinements fixed by h are Q+B(v,−) for v in E; all are minus type exactly when Q vanishes identically on E. Double-counting fixed minus refinements therefore gives δ as the sum of 1/(|C_H(h)|·2^dim(E)) over precisely those classes. This needs one fixed-space calculation per class, not enumeration of Sp(2n,2).",
    "progress_signal": "Recover the n=3 fraction as a control, then record the contributing classes and exact sum A/B at n=4. Test 325A−89B<0."
  },
  {
    "idea": "Screen A_n on k-subsets for n≥5, k≥2, and 325k<89n; do not restrict to odd n.",
    "why": "Complementation permits k≤n/2. Cycles longer than n−k force derangements, and their disjoint events give δ≥k/n after accounting for parity. Thus the stated restriction keeps every possible violation with k≥2. The odd-n, small-k proposal is a cheap subrange, not a separate action.",
    "compute": "Enumerate cycle types with multiplicities a_j and even parity n−Σa_j. A type deranges exactly when no submultiset of its lengths sums to k; add 2/∏(j^a_j a_j!) for each such type. For fixed k, batch many n by tracking parity and a bit mask of attainable sums through k: the cycle of the least remaining letter has length j uniform from 1 to the number of remaining letters.",
    "progress_signal": "The (9,2) control gives 2789/6480, not a violation. For a negative result of the comparison 325A−89B, retain (n,k) and the exact cycle-type sum A/B."
  },
  {
    "idea": "Close the proposed odd-dimensional PSL_d(q) projective-point family without a parameter sweep.",
    "why": "The near miss PSL₃(4) is the minimum in the proposed cubic subfamily. In dimensions d>3, a degree-three truncation already proves a uniform lower bound.",
    "compute": "For d=3 and 3 dividing q−1, the norm-one torus has order T=q²+q+1. Its T−3 nonscalar elements give irreducible cubics in Frobenius orbits of three, hence δ=(T−3)/(3T)≥2/7. For d>3 put Q=q−1 and e_λ=dim ker(g−λI) for g uniform in SL_d(q). Set P_g(t)=∏_λ∏_{i=0}^{e_λ−1}(1−q^i t), over nonzero field scalars. The coefficient [t³]P_g(t)/(1−t) is 1 for a derangement and nonpositive otherwise: in the latter case a factor 1−t cancels. Through degree three, the average of P_g is (Σ_{j=0}³ (−t)^j/∏_{i=1}^j(q^i−1))^Q, by subspace Möbius inversion in each eigenspace and transitivity of SL_d(q) on independent frames of length at most three.",
    "progress_signal": "Extracting the coefficient after division by 1−t gives δ≥(1−Q⁻²)/3+q/(Q(q³−1)). The proposed gcd condition forces q≥4, so this exceeds 8/27>89/325. Neither the cubic nor the higher-dimensional subfamily yields a counterexample."
  },
  {
    "idea": "Close both A_{3m} partition proposals with the same long-cycle certificate: three blocks of size m and m blocks of size three.",
    "why": "These are different actions, but the same cycle lengths obstruct both. In particular, the proposed search through m=59 for partitions into triples is unnecessary.",
    "compute": "Let J contain lengths coprime to 6 in (3m/2,2m] and lengths not divisible by 3 in (2m,3m−2]. None can occur in a fixed partition of either kind: on an orbit of r blocks of size b, each point-cycle length is r times an integer at most b. The listed long-cycle events are disjoint, giving δ≥B_m=Σ_{j∈J}1/j+2·1_{m even}/(3m−1). Counting residues gives B_m≥11/36−5/(3m)>89/325 for m≥53.",
    "progress_signal": "Exact summation of B_m for 2≤m≤52 leaves only m=5 below threshold. There a 7-cycle also obstructs both actions and cannot coexist with an 11- or 13-cycle. Accounting for two 7-cycles gives δ≥1/7−1/49+1/11+1/13=2034/7007>89/325."
  },
  {
    "idea": "Close all cyclic simple groups C_p at once.",
    "why": "A faithful transitive action of C_p has trivial point stabilizer, so the regular action is the only case.",
    "compute": "In the translation action on Z/pZ, x+a=x holds exactly for a=0. Thus p−1 of the p elements derange.",
    "progress_signal": "The minimum is δ(C₂)=1/2>89/325. The exact exclusions support the bound, but do not prove it for all finite simple transitive groups."
  }
]
