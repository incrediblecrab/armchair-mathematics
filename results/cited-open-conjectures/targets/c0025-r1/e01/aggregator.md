[
  {
    "idea": "Run one class-fusion sweep for seven sporadic coset actions: HS/M22, McL/M22, Co3/M23, Co2/M23, Fi22/(2·PSU6(2)), Fi23/(2·Fi22), and Fi24′/Fi23.",
    "why": "These are the cheapest exact tests. Each Mathieu stabilizer contains elements of every prime order occurring in its ambient group, and Fi23 misses only the prime 29 in Fi24′. This makes class coverage worth measuring, but does not predict the result.",
    "compute": "For each actual embedding H < G, take its verified GAP Character Table Library fusion f. Let Z be the G-classes absent from the image. An element fixes a coset exactly when it is conjugate into H, so the exact derangement count is D = Σ_{j∈Z} |G|/|C_G(g_j)|. Distinguish embeddings if their fusion images differ.",
    "progress_signal": "Record the embedding, missed class labels, centralizer orders, and integer 325D − 89|G|. A negative integer certifies a counterexample without constructing the coset action."
  },
  {
    "idea": "Test ²F₄(8) on the lines of the Ree–Tits octagon, then use the same calculation for q = 2^(2m+1), m ≥ 1.",
    "why": "This is the closest structural lead: at q = 2 the action restricted to the simple derived subgroup attains equality. That restriction is not a counterexample and does not give the value at q = 8. The proposed large-q limit is 11/16, so small parameters deserve priority.",
    "compute": "Use the parabolic P with Levi roots {1,4} in Bourbaki numbering. Form π = Ind_P^G(1) from the five principal-series rows labelled by the constituents of Ind_⟨s⟩^I₂(8)(1), where s is the panel reflection of parameter q. Check π(1) = (q²+1)(q³+1)(q⁶+1). Split generic class families wherever the zero test varies. A family of M classes with centralizer order c contributes M/c to δ exactly when π vanishes there.",
    "progress_signal": "Produce the zero rows and their exact weights at q = 8. If their sum is not below 89/325, substitute q = 2x², x = 2^m, in the generic weights and use exact sign tests on each parameter case rather than extrapolating from q = 8."
  },
  {
    "idea": "Use a determinant-filtered cycle index for PSL_n(q), concentrating the search on planes for even q and n ≥ 5 rather than duplicating the projective-point search.",
    "why": "In dimension three, points and planes are dual and both give δ = (1 − gcd(3,q−1)/(q²+q+1))/3 ≥ 2/7. In dimension four, matrices of type irreducible cubic plus linear already contribute (q³−q)/(3(q³−1)) ≥ 2/7 to plane derangements: the cubic determines the unique linear eigenvalue making the determinant one.",
    "compute": "Put h = q−1, b = qh/2, and E_Q(z) = Σ_{j≥0} (−z)^j/∏_{i=1}^j(Q^i−1). Set e = 1 for planes and e = 0 for points. Define C_d(z) = E_{q^d}(z^d)^(h/d), multiplying it by E_{q^(2d)}(z^(2d))^(b/d) only for planes. Then δ is [z^n] of (1+ez)C_1(z)/(1−z) + Σ_{d|gcd(n,h), d>1} φ(d)C_d(z). Truncate at degree n. For planes this counts exactly the matrices with no quadratic primary factor and at most one linear factor counted with multiplicity.",
    "progress_signal": "Start the plane search at (n,q) = (6,4), the first new member of the proposed PSL_{3m}(4) family. Report the parameter and exact coefficient A/B; a hit requires 325A < 89B. The proposed point cases with n ≥ 4 and gcd(n,h) > 1 can be screened out uniformly: alternating truncation through degree three gives the untwisted term at least (1−1/(q²+q+1))/3 ≥ 4/13. Each nontrivial character costs at most 1/(8(q+1)²): for k = n/d ≥ 2 use (h/(d(q^d−1)))^k/k!, and for k = 1 use d = n ≥ 4. There are at most q−2 such characters, so δ ≥ 4/13 − 1/96 > 89/325."
  },
  {
    "idea": "Sieve A_n actions on unordered partitions into b blocks of size a, then enumerate cycle types only for surviving pairs. Treat three blocks as a special case, not a separate search.",
    "why": "A point-cycle traversing j blocks has length ij with i ≤ a and j ≤ b. Forbidden lengths above n/2 therefore give disjoint, exactly weighted derangement events. This filter is cheap; generating every realizable cycle type can be expensive.",
    "compute": "For n = ab ≥ 6, sum 1/k over n/2 < k ≤ n−2 not of the form ij with 1 ≤ i ≤ a and 1 ≤ j ≤ b. Discard a pair if this lower bound reaches 89/325. The proposed interval bounds restrict the search to max(a,b) < 128, and to a ≤ 66 when b = 3. For each survivor, generate realizable cycle types by multiset unions of packets rλ, where λ partitions a, rλ multiplies each part by r, and the packet lengths r sum to b. Each packet represents one r-cycle of blocks. Deduplicate types before counting.",
    "progress_signal": "For each realizable even type with multiplicities m_i, add n!/∏_i(i^m_i m_i!) to the covered count C. The exact derangement count is D = n!/2 − C. A certificate is an ordered pair (a,b), the reproducible type sum, and 650D < 89n!; failure of the long-cycle sieve alone is not evidence of a hit."
  }
]
