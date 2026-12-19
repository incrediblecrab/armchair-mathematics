[
  {
    "idea": "Test Ω₈⁺(2)/A₉ and Ω₁₀⁻(2)/A₁₂, with the alternating stabilizers embedded by their binary permutation modules.",
    "why": "A₉ contains every prime divisor of |Ω₈⁺(2)|, and A₁₂ misses only 17 in Ω₁₀⁻(2). A missing-prime screen is therefore blind in the first case; the decisive question is which individual orthogonal classes the alternating subgroup meets.",
    "compute": "On the even-weight vectors of F₂ⁿ take Q(x) = wt(x)/2 mod 2. For n=9 use this space directly; for n=12 quotient by the all-ones line. Embed Aₙ by coordinate permutations. Take one representative of each Aₙ-class, merge representatives conjugate in G = Ω(Q), and compute their G-centralizer orders. Use G-conjugacy, not full orthogonal-group conjugacy or triality. The n=9 coset degree is 960.",
    "progress_signal": "For the distinct hit classes compute F = Σ 1/|C_G(h)|. The list of representatives and centralizer orders certifies δ = 1−F exactly; a violation requires 325F > 236."
  },
  {
    "idea": "Test PSp₄(q) on unordered orthogonal decompositions into two nondegenerate planes, for q = 3, 5, 7, 9.",
    "why": "An element can derange every individual plane but fix a decomposition by exchanging its two halves. These extra fixers are exactly what a single-plane computation misses. An exchanging lift has trace zero, so their contribution can be isolated cheaply.",
    "compute": "List the q²(q²+1)/2 pairs {U,U⊥}, at most 3,321 pairs. For each Sp₄(q)-class representative g, first test whether it fixes any nondegenerate plane. Only for trace-zero representatives failing that test, check whether gU = U⊥ for some U. Weight both tests by class size. The central scalars act trivially, so the resulting proportion is unchanged in PSp₄(q).",
    "progress_signal": "Record the plane-derangement count D₁ and the class-size sum S of the exchange-only fixers. The exact projective derangement count is (D₁−S)/2; the test is 325(D₁−S) < 89|Sp₄(q)|."
  },
  {
    "idea": "Test the Rudvalis group Ru in its degree-4,060 action with stabilizer H = ²F₄(2), the full Tits-group extension.",
    "why": "Here the Tits group occurs inside the stabilizer, not as the acting group. H contains elements of orders 5 and 13 and misses only the parent primes 7 and 29. The rank-three action allows an exact test without enumerating Ru or its cosets.",
    "compute": "Use the ordinary character tables and the class fusion for the full H in Ru to induce its trivial character π. Independently check the rank-three decomposition: the nontrivial constituents have degrees 783 and 3,276. Use the actual fusion to identify constituents if a degree is ambiguous; inducing from ²F₄(2)′ instead tests the wrong action.",
    "progress_signal": "Publish the Ru class labels with π(C)=0 and their sizes. Their sum D includes mixed-order derangements that a prime-order count misses and settles this action by the sign of 325D−89|Ru|; only a negative sign is a counterexample."
  }
]
