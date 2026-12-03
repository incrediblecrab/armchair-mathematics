[
  {
    "idea": "Screen all cubic bias maps before searching cubic truth tables. Test single gates first, then two-gate cycles.",
    "why": "One amplification lemma covers both searches. If a sign-mean response Q fixes a in (-1,1), independently pin each leaf of its k-fold composition to sign(a) with probability |a|. The expected singleton sum after restriction is (1-|a|)Q'(a)^k, and degree is at most d^k. Thus |Q'(a)|²>d suffices, without a dyadic encoder or an approximate fixed point.",
    "compute": "A Boolean cubic has at most 12 relevant bits. Enumerate the 676 choices of endpoint signs u,v and sensitivities s₊,s₋ in {0,…,12}. Hermite-interpolate Q from Q(1)=u, Q(-1)=v, Q'(1)=u·s₊, Q'(-1)=-v·s₋. Isolate fixed points with Q'²>3; for surviving pairs of admissible maps, test D∘Q with threshold 9. Check Boolean realizability by endpoint constraints and Walsh cancellation above degree three.",
    "progress_signal": "A realizable map or pair and a rational isolating interval give a finite target for answer_notP. An interpolated polynomial alone is not a gate."
  },
  {
    "idea": "Prove the inexpensive Hamming-layer exclusions before running uniform-bias searches.",
    "why": "Two exact identities replace both the cubic Walsh-support classification and the proposed 11-bit majority-edit search. They give useful Lean results even if no amplifier is found.",
    "compute": "Let A_j be the mean on layer j. On seven bits verify 16L=7(A₁+A₂-A₅-A₆) for degree at most three, where L is singletonSum. Quarter-integrality and restriction reduce L>3/2 to seven bits with L=7/4. Equality forces the negative-output counts on layers 1 and 5 to be 0 and 21, but every bit monomial of degree at most three has the same incidence parity on those layers. On 11 bits verify 16L=A₀+33A₃ for odd quintics by checking character sizes 1,3,5.",
    "progress_signal": "These lemmas give the sharp uniform cubic bound 3/2 and the odd 11-bit quintic bound 17/8<√5. The latter eliminates the entire 11-bit edit search, not just symmetric edits."
  },
  {
    "idea": "Consolidate the odd quintic searches around the first admissible score, 9/4.",
    "why": "Oddness gives balance, so disjoint iteration raises the singleton sum to its kth power while degree is at most 5^k. Quintic singleton coefficients are multiples of 1/16, making 9/4 the first possible score above √5.",
    "compute": "Start with the 35 orbit signs for one distinguished bit and three interchangeable four-bit blocks. Impose exact degree and score constraints. Next test the 12-bit profile with negative counts (0,3,9,1,9,162,462) through layer six, fixing the three negative singletons by permutation. The proposed 13-bit counts (0,3,12,10,10,171,624) are the padded profile: search them separately only to allow genuinely 13-bit realizations. For exhaustive 12-bit feasibility, drop the profile, keep 2048 antipodal signs, cancel Walsh levels 7,9,11, and require half-cube score at least 4608.",
    "progress_signal": "Independently recompute the integer Walsh transform of any hit. Failure of an orbit or profile search does not eliminate the unrestricted 12-bit instance."
  },
  {
    "idea": "Test the explicit quartic biased amplifier, alongside a profile-first screen for smaller quartic gates.",
    "why": "The proposed Q(p)=7p-17p²+10p³+p⁴ already has a certified slope gap: at r=(√145-11)/2 it fixes r and Q'(r)=-2-12(r-1/2)². Only Boolean realizability is missing.",
    "compute": "On 13 bits impose integer multilinear coefficients through degree four, Boolean evaluations, and level sums (0,7,-17,10,1). Fix the seven positive singleton coefficients. Exactly 285 of the 286 weight-three inputs must be accepted, so fix the exceptional triple up to its intersection size with those seven coordinates. For the eight-bit screen, enumerate layer counts A₀,…,A₄, determine A₅,…,A₈ by vanishing higher power coefficients of Q, and test Q(p)=p, Q'(p)²>4 before solving any truth table.",
    "progress_signal": "A satisfying table plus the fixed-point restriction lemma gives the counterexample family. An infeasible 13-bit instance rejects that profile at that arity only."
  },
  {
    "idea": "Merge the monotone block searches: test both diagonal and antidiagonal crossings for each enumerated table.",
    "why": "For a response R, either R(p)=p or R(p)=1-p can work. In the second case the complemented gate has response 1-R, fixes p, and retains the absolute slope. No separate dual-pair construction is needed.",
    "compute": "Enumerate the 48,620 upper sets of {0,…,8}² and the 232,848 upper sets of {0,…,3}³. Compute exact degree d by mixed forward differences and R by binomial weighting. Test both crossing equations and R'(p)²>d by exact root isolation. Only then escalate to five triples: impose monotonicity, degree at most seven, opposite crossing signs at 3/8 and 2/5, and Bernstein coefficients of R' at least 8/3 on that interval.",
    "progress_signal": "One count table and a rational interval certifying the crossing and derivative gap suffice. The larger five-triple feasibility test is sufficient, not exhaustive."
  },
  {
    "idea": "Test unequal-depth threshold composition rather than searching for a uniform equal-depth threshold amplifier.",
    "why": "There is a checkable exclusion for the simpler search: the lightest relevant threshold bit has a pivotal indicator supported on an antichain. For r relevant bits this gives 2r+1≤3d, while (E|ΣXᵢ|)²≤(2r+1)/3. Unequal depths instead exploit which variables occur together in Fourier supports.",
    "compute": "Enumerate sorted weights in {1,2,3} on four through eight bits with odd total. Compute singleton coefficients aᵢ and all nonzero Walsh supports. Test Σaᵢrᵢ>1 and Σ_{i∈S}rᵢ²<1 for every support S, with 0<rᵢ<1. Convexity permits one unknown per weight class. For the exclusion lemma, interpolate parity on the possible support sizes [m-e,e] of a nonzero degree-e antichain indicator on m bits.",
    "progress_signal": "A strict feasible point can be rounded to common-base powers to obtain integer recursion delays. A negative scan excludes only the specified weights; the antichain lemma separately gives a threshold-subclass result."
  },
  {
    "idea": "Test the adaptive charged-query route to answer_P.",
    "why": "Stop when all remaining singleton coefficients vanish and charge only a query with nonzero current singleton coefficient. Martingale orthogonality and Cauchy–Schwarz give singletonSum(f)²≤T(f)·Var(f), where T is the minimum expected charge. Thus T(f)≤K·deg(f) would suffice.",
    "compute": "Enumerate four-bit tables with zero quartic Walsh sum and bucket them by their four cubic Walsh sums. Pair tables in the same bucket to obtain exactly the five-bit tables of degree at most three. Compute T by exact dyadic dynamic programming over coordinate restrictions, with zero cost at stopped leaves.",
    "progress_signal": "Record the largest T/deg and an attaining table. A ratio above one rejects K=1, not the route; equality cases are concrete tests for an inductive query-selection lemma."
  },
  {
    "idea": "Test the mixed-sign biased quartic amplifier at p=1/4.",
    "why": "Signed response slopes can miss gates whose biased singleton contributions cancel. For output bias q and conditional differences Δᵢ, the inequalities L>8q and 3L>8(1-q), where L=Σ|Δᵢ|, permit a dyadic bias correction with gain bL>2.",
    "compute": "Use 256 binary truth values on eight bits and cancel Walsh levels above four. For j=0,…,8 replace L in both strict inequalities by Σ_{i≤j}Δᵢ-Σ_{i>j}Δᵢ. Permutation symmetry makes the nine sign patterns exhaustive. Clear denominators using the exact Bernoulli(1/4) weights.",
    "progress_signal": "For a hit, exhibit dyadic a,b with a+bq=1/4, 0≤a≤1-b, and bL>2. These certify the bias-restoring gate; fair-input sign flips turn the amplified singleton mass into singletonSum."
  },
  {
    "idea": "Use one mixed-difference solver for the remaining balanced block-symmetric gate searches.",
    "why": "Both searches need only balance, a strict singleton-score gap, and a degree certificate. The block-count representation enforces degree exactly without expanding the full truth table.",
    "compute": "First test five distinguishable triples with antipodal oddness: 512 sign decisions, all mixed differences of total order above seven zero, and integer margin score at least 86696. Then test six distinguishable triples at degree four: impose binomial-weighted balance and integer margin score at least 2¹⁹+1. In both cases the margin at count vector k is n-2|k|.",
    "progress_signal": "A table gives a balanced seed with L>√7 or L>2, respectively. Check the score and degree independently before formalizing iteration."
  },
  {
    "idea": "Reuse the six-triple solver for the sparse ternary-vote construction.",
    "why": "This searches for an event rather than a balanced gate. Three independent votes and a fair tie bit give an exact amplification test; no Gaussian approximation is needed.",
    "compute": "On the six-triple count grid impose B∩(-B)=∅, Pr(B)=1/8, degree(1_B)≤5 by mixed differences, and E[(ΣXᵢ)1_B]≥3/4 by binomial weighting. For a hit set Z=1_B-1_{-B} and use the sign of three votes, breaking ties with a fresh fair sign.",
    "progress_signal": "The resulting balanced gate has degree at most 16 and singleton sum at least 513/128>4. A negative result excludes only this block-symmetric event family."
  },
  {
    "idea": "Keep selector regularization as a lower-priority positive route, with an explicit stopping criterion.",
    "why": "Selecting among independent copies of f preserves its entire common-bias response and hence its singleton sum. This reduces P to a low-influence subclass at constant-factor degree cost, but comparison of unbiased output laws alone does not bound the desired derivative.",
    "compute": "For d≥2 choose maximal w with w²2^w≤d. Select the first all-true block among w2^w disjoint w-bit blocks, using a distinct fallback copy. Prove the response identity by conditioning, degree at most 2d by expansion, and maximum uniform influence at most 2^(1-w) by bounding selection and pivotal probabilities.",
    "progress_signal": "The selector lemma is a checkable partial reduction. Proceed to Gaussian replacement only with a dimension-free estimate for the common-bias derivative; a small error at bias zero is not that estimate."
  }
]
