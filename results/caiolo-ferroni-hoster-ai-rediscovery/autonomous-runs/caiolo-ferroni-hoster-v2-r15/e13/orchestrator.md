{
  "action": "deepen",
  "reason": "The corank-three search assumed the dual was simple. Repeating a point in the dual creates a series class in the matroid being tested; its size can grow independently of the other classes. An exact recurrence lets one search all bounded multiplicity patterns, not just uniform repetitions.",
  "hypothesis": {
    "idea": "Test M_s=N_s^*, where N_s has s_i copies of each nonzero column i of F₂³ or F₂⁴. Prioritize unequal multiplicities on intersecting lines. In F₂³ search 0≤s_i≤5 for all seven directions. In F₂⁴ allow multiplicity up to five on three marked directions and zero or one elsewhere; test both a collinear triple and an independent triple. Zero multiplicities include every restriction of each core.",
    "why": "The simple rank-three line-count formula does not cover these duals. A singleton on a line can be a coloop of a restriction, while two copies protect each other from being coloops. Changing multiplicities therefore changes which complements are flats, not merely how many labeled subsets represent each flat.",
    "compute": "Write d_s=Σs_i−rank(support s). Call s cyclic if N_s has no coloops, including s=0. For cyclic s, the flats of M_s are exactly the complements of cyclic submultisets u≤s; contraction by such a flat gives N_u^*. Thus AH*=V gives H_0=1 and H_s=(−x)^{d_s}−Σ_{cyclic u<s}(∏_i binom(s_i,u_i))(−1)^k(1+x+⋯+x^k)H_u, with k=d_s−d_u. Compute each cyclic state once in increasing nullity; batch the sums by nullity with coordinatewise binomial transforms. Screen via the gamma polynomial. For any apparent failure, report the column multiplicities and independently recompute H_s by reduced-kernel inversion, with exact Sturm variations and squarefree degree."
  }
}
