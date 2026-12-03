[
  {
    "idea": "Prove the dimension-free cubic bound `singletonSum f ≤ 3/2` by relating the singleton sum to sensitivity at one corner, then test the same method for quintics.",
    "why": "For an odd Boolean cubic g, its expectation under independent signs of mean t is h(t)=at+bt³, where a=singletonSum g. If ε=g(1,…,1) and s is the number of sensitive coordinates there, then h(1)=ε and h′(1)=εs. Hence a=ε(3−s)/2. This also covers non-odd cubics: the odd lift G(x,z)=z f(zx) has degree at most three, and reflecting z if necessary gives singletonSum G=singletonSum f+|average f|.",
    "compute": "Prove s≤6 by contradiction. Restrict to seven sensitive coordinates and let q(j) be the fraction of weight-j inputs whose output differs from the corner. Symmetrization makes q cubic, with q(0)=0 and q(1)=1. Interpolation gives 35q(1)=12q(0)+28q(2)−7q(5)+2q(7)≤30. For degree five, add the radius-two layer statistic, which determines h″(1) and hence the remaining coefficient of the odd quintic.",
    "progress_signal": "The cubic argument has an exact contradiction ready to formalize and rules out every degree-three uniform amplifier, regardless of arity. The quintic test is whether the feasible corner statistics force |h′(0)|≤√5."
  },
  {
    "idea": "Search for a balanced quintic counterexample using a small integer program on block-Hamming weights rather than an unrestricted truth table.",
    "why": "For a Boolean function symmetric within blocks of sizes b, its table u(j) is indexed by the vector of block weights. Its exact multilinear degree is at most five iff every mixed forward difference Δ^αu(0) with |α|>5 vanishes: these differences are precisely the coefficients in the binomial basis. Thus the degree constraints are linear integer equations, not a relaxation.",
    "compute": "Start with b=(3,4,5), only 120 table entries, then split the last block to get b=(3,4,4,1). Impose u(j)∈{−1,1} and u(b−j)=−u(j). Maximize M=Σ_j (∏ᵢ binom(bᵢ,jᵢ)) u(j)(12−2Σᵢjᵢ). The exact success test is M>0 and M²>5·4¹².",
    "progress_signal": "A winning table is a finite Lean witness: its singleton sum is M/2¹², and balanced block iteration raises this sum to the kth power while degree stays at most 5ᵏ, proving `answer_notP`. An exact optimum below threshold instead excludes the specified symmetry class."
  },
  {
    "idea": "Look for amplification at a nonuniform fixed point, even when the gadget has too little singleton mass at the uniform input.",
    "why": "Let h(p)=Pr[f(X)=−1] when each input sign is negative independently with probability p. Block composition composes these polynomials, and h′(1/2)=singletonSum f. An interior fixed point p₀ with |h′(p₀)|>√deg(f) suffices; p₀ need not be dyadic or equal to 1/2.",
    "compute": "Enumerate all four-input tables, grouping them by degree and Hamming-layer counts. Extend to five inputs by pairing cofactors of degree at most d whose degree-d Fourier coefficients agree, so the resulting table still has degree at most d. For each distinct diagonal polynomial, isolate the roots of h(p)−p in (0,1) and test h′(p)²>d by exact polynomial arithmetic.",
    "progress_signal": "A certified root gives a route back to uniform inputs: initialize each leaf with a monotone binary threshold on O(k) fair bits whose output probability approximates p₀ exponentially closely. Its uniform derivative is bounded away from zero by its most significant bit. The first k iterates can then stay where |h′|≥λ>√d, giving derivative magnitude at least cλᵏ at degree O(k)dᵏ. Without a hit, the enumeration exactly excludes this biased mechanism through five inputs."
  }
]
