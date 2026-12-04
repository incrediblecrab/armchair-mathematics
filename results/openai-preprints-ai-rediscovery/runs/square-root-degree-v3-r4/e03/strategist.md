[
  {
    "idea": "Aim for ¬P by giving different inputs of a balanced gate different recursion budgets. This can amplify a gate even when its ordinary singleton sum is below √degree.",
    "why": "Reflect inputs so aᵢ = |f̂({i})| are the singleton coefficients. Seek positive weights bᵢ < 1 with max_{S∈supp(f̂)} Σ_{i∈S} bᵢ ≤ 1 but Σᵢ aᵢ√bᵢ > 1. Then Σᵢ aᵢ bᵢˢ > 1 for some s > 1/2. At budget t, feed the gate disjoint copies with budgets bᵢt, stopping at a dictator before any child budget falls below 1. Induction gives degree ≤ t but singleton sum ≥ c tˢ: degree uses the maximum over supported monomials, whereas singleton sums add with weights aᵢ. Balance is preserved throughout.",
    "compute": "Start with the reported six-bit cubic mask, all balanced four-bit gates, and all 65,536 antipodal five-bit gates. Optimize over rᵢ = √bᵢ, then check a strict witness using rational arithmetic: (Σᵢ aᵢrᵢ)² > max_S Σ_{i∈S} rᵢ². Discard any gate having one supported monomial containing all nonzero singleton indices; Parseval rules it out.",
    "progress_signal": "A strict rational witness gives a constructive counterexample family. For a negative catalogue result, certify each gate by a distribution on supported monomials with inclusion probabilities pᵢ satisfying Σ_{aᵢ>0} aᵢ²/pᵢ ≤ 1; Cauchy–Schwarz then excludes every choice of weights."
  },
  {
    "idea": "Aim for P with a scalar sum-of-squares certificate for d − singletonSum², using Boolean convolution identities rather than shell profiles.",
    "why": "For antipodal degree ≤ d, keep variables a_S only on odd levels ≤ d, setting the rest to zero. Booleanity gives g_T := Σ_S a_S a_{S△T} − 1[T=∅] = 0. A uniform certificate modulo these identities would prove the antipodal bound and hence P. There is a concrete reason to try quartic certificates rather than quadratic ones: on nine signs, put z = Σᵢxᵢ/9. The cubic vector (3z−4z³, ((xᵢ−z)(4z²−1)/3)ᵢ) has pointwise norm one, yet its first component has singleton sum 143/81 > √3. Its Fourier Gram matrix therefore defeats the quadratic relaxation.",
    "compute": "Use (n,d) = (9,3) as the pilot. Pool moments under coordinate permutations and solve for 3 − (Σᵢa_{ {i} })² = Σⱼ hⱼ² + Σ_T r_T g_T with deg hⱼ, deg r_T ≤ 2. First reproduce the explicit quadratic obstruction, then test whether the quartic constraints remove it.",
    "progress_signal": "A rational quartic certificate identifies scalar identities worth extending in n and d. Conversely, rational feasible fourth moments with objective > 3 would exclude this certificate order already for cubics, without mistaking a relaxation gap for a counterexample."
  },
  {
    "idea": "Aim directly for an antipodal degree-seven counterexample among graph properties on six vertices, using the 15 edge signs as inputs.",
    "why": "Vertex relabeling preserves incidence between edges, unlike symmetry within coordinate blocks: the gate can distinguish a triangle from a three-edge star. There are only 156 unlabeled graphs on six vertices. Complement pairs them without fixed points, so 78 sign choices specify an actual antipodal truth table, not a profile that still needs lifting.",
    "compute": "For each representative H of an odd edge count greater than seven, impose Σ_G f(G)(−1)^|E(G)∩E(H)| = 0, summing over labeled graphs and collecting coefficients by complement-paired isomorphism class. Maximize the integer B = Σ_G f(G)(15−2|E(G)|) by exact pseudo-Boolean search. If the full vertex symmetry is infeasible at the target, rerun with one distinguished vertex; the underlying table still has only 32,768 entries.",
    "progress_signal": "An assignment with B > 0 and B² > 7·4¹⁵ is a seed. Its complete Walsh transform independently checks both the objective and every forbidden coefficient before Lean formalization. A checkable infeasibility certificate instead excludes the entire tested graph-property family."
  }
]
