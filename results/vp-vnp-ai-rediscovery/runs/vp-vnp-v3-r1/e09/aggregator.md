[
  {
    "idea": "Prove an all-field superlinear lower bound for the circuit-size profile W_F.",
    "why": "This targets unrestricted circuits directly. For n=2^k, a linear-budget verifier can share the powering in f=Σᵢ yᵢxᵢⁿ, while differentiating f recovers n independent powers. The proposed bound rules out every linear profile, though not a quadratic one.",
    "compute": "Recover and audit the Lean definition of W_F. With witness bits bᵢ, form S=Σᵢbᵢxᵢ and scan (A,L) from (1,0), updating to (A(1−bᵢ), L(1−bᵢ)+Ayᵢbᵢ). Prove the Boolean sum of SⁿL is f within budget 16n. Reverse-differentiate an s-gate output using at most 3s total multiplications. Over the algebraic closure, impose xᵢⁿ=1 in characteristic other than two and xᵢⁿ=xᵢ in characteristic two.",
    "progress_signal": "The verifier budget checks first. The decisive second milestone is a circuit-graph Bézout bound counting nⁿ distinct points, giving 3W_F(16n) ≥ nk."
  },
  {
    "idea": "Patch a characteristic-zero infeasibility certificate only at the primes dividing its cleared denominator.",
    "why": "This is the cheapest exact use of the joint-ideal reduction. It allows a different hard index at each exceptional prime; it does not demand one index hard over every field.",
    "compute": "Prove that if a positive integer N belongs to I₀ and 1−p hₚ belongs to Iₚ for every prime p dividing N, then the sum of the ideals contains 1: modulo that sum, N is both zero and a unit. Test the one-gate targets X+6, X+10, X+15. Starting with N=6, the last target patches characteristic 2 and the middle target patches characteristic 3.",
    "progress_signal": "Lean proves joint infeasibility while every pair remains feasible in some characteristic. Applying this to P still requires the audited universal-template reduction and actual obstructions for every exponent."
  },
  {
    "idea": "Screen the tagged matching pencils for two symbolic determinant shortcuts: a common symmetrizer or hidden rank-one color directions.",
    "why": "Both tests retain the tags as indeterminates, so the fixed-probe lower bounds do not apply. They can be run on compiler gadgets before attempting a general extractor.",
    "compute": "For D=[∏ᵢtᵢ]det(ΣᵢtᵢAᵢ) in characteristic two, prove that if S is invertible and all SAᵢ are symmetric, then D=det([ (SAᵢ)ⱼⱼ ]ⱼᵢ)/det(S). Solve the symmetry equations coefficientwise. Separately prove that an invertible color change scales D by its determinant and that an exposed Eᵢⱼ slice deletes row i and column j. Check D(I₃,I₃+E₁₂,X)=X₂₁.",
    "progress_signal": "A complete gadget family admits cheap symmetrizers, or polynomial-cost basis changes and rank-one eliminations leaving only O(log m) colors. Passing isolated examples is not enough; the multiplicity-preserving compiler must also be verified."
  },
  {
    "idea": "Exclude the 3+1 mixed-cut decomposition of the binary K₄ tensor using shared factors across restrictions.",
    "why": "Unlike another single diagonal restriction, this gives a concrete incompatibility between individually feasible blocks. The argument uses matrix rank only and works in every characteristic.",
    "compute": "Fix both copies of edge 34 to zero and the two copies of edge 12 to i,j. In the 12|34 flattening, verify that diagonal blocks are 16×16 permutation matrices and off-diagonal blocks vanish. A single 13|24 product restricts to Aᵢ⊗Bⱼ with 4×4 factors. Three 12|34 products have total rank at most three.",
    "progress_signal": "The diagonal blocks force rank(Aᵢ)rank(Bᵢ)≥13, hence all factors are invertible. An off-diagonal block then requires rank at most three to cancel rank 16. A Lean proof excludes this allocation without claiming to exclude 2+1+1."
  },
  {
    "idea": "Compress coefficient-ideal certificates with algebraically independent symbolic probes.",
    "why": "This can reduce the number of feasibility equations without losing characteristics. The certificate sought is a primitive integer polynomial in the probes, not a purported test set of ground-field points.",
    "compute": "For one layout with h scalar parameters, use h+1 independent probe tuples. Prove that its evaluation ideal contains a primitive probe-only polynomial iff the layout cannot fit the target over any field, using localization and the transcendence-degree bound. Test gᵢ=(Tᵢ+c)²−Tᵢ²−Tᵢ via 4(T₁g₂−T₂g₁)−(2c+1)(g₁−g₂)=T₁−T₂.",
    "progress_signal": "The single-layout equivalence checks over ℤ, followed by a pooled version allowing different indices to obstruct different fields. This compresses certificate searches; it does not produce the asymptotic obstructions."
  },
  {
    "idea": "Factor two-option matching instances into independent binary components.",
    "why": "This gives a low-cost positive circuit result: exponentially many matchings can be summed without enumerating them. It also gives a measurable test on the tagged compiler's residual instances.",
    "compute": "Make each color an edge between its two possible rows. Indegree one requires each connected component to be unicyclic; branches are forced and the cycle has two orientations. Repeat for columns, including loops and parallel edges. Combine the pins and XOR equations on the same option bits, then multiply the component weight sums.",
    "progress_signal": "Prove a linear gate bound, with zero for inconsistent constraints and each valid matching monomial counted once. For higher-choice colors, measure the product of their arities: conditioning helps asymptotically only if that cost is polynomial or the residual computations can be shared."
  },
  {
    "idea": "Extract weighted 3D matching as an ordinary homogeneous layer of a binary parity enumerator near graph incidence.",
    "why": "This avoids exponential-index coefficient extraction and has an explicit structural parameter: the rank of the perturbation from a graph incidence matrix.",
    "compute": "For E(H,b;z)=Σ_{Hu=b}∏_{i:uᵢ=1}zᵢ, prove that the degree-m layer for triple incidence and b=1 is perfect matching: 3m incidences must cover 3m vertices oddly. For H=D+avᵀ, substitute wᵢ=zᵢg^(vᵢ) with g²=1 and check E(H,b;z)=[1]E(D,b;w)+[g]E(D,b+a;w). Implement the graphic case by parity-padded port cliques and a Pfaffian in characteristic two.",
    "progress_signal": "A checked rank-t extractor costs 2^O(t) times polynomial size. The relevant compiler test is whether t=O(log m) on a complete family, not whether selected graphic examples pass."
  },
  {
    "idea": "Test two-rail Pfaffian encodings of tagged constraints after certifying the one-rail obstruction.",
    "why": "A compatible local encoding would sum assignments by tensor contraction rather than by scalar probes. A small invariant filters out impossible gadgets before a larger feasibility search.",
    "compute": "In characteristic two, prove that J=[st]det(sM₀+tM₁) scales by determinants under independent invertible changes on the three legs. Weighted equality has J=z, whereas a parity-pure ternary signature has J=0. Then impose LE=I for a 4×2 encoder and 2×4 decoder and test the six-port Pfaffian identities for encoded clause and copy tensors coefficientwise in their tags.",
    "progress_signal": "Either obtain explicit compatible gadgets with polynomial tag weights and verify exact contraction, or produce an infeasibility certificate for the specified encoding. Failure of one encoding does not rule out larger gadgets."
  },
  {
    "idea": "Stratify fixed-budget verifier families by generic circuit feasibility.",
    "why": "This distinguishes generic hardness from exceptional hard verifiers in W_F. Testing over the algebraic closure of the function field avoids falsely rejecting layouts whose constants are algebraic but not rational functions.",
    "compute": "On an irreducible degree-valid verifier locus, prove that a generically feasible output layout specializes throughout a nonempty open set by integrality and lying-over. In the infeasible case clear denominators in a Nullstellensatz certificate for each layout. Test (uX+1)²=tX²+1 in characteristic two, where u²=t has no solution in k(t) but specializes over every point of an algebraically closed k.",
    "progress_signal": "Obtain a checked dense-open conclusion in both cases and recurse on the closed remainder. A collapse would still require one polynomial budget across all strata and all m."
  },
  {
    "idea": "Test characteristic-three Euler projectors on the weighted matching polynomial.",
    "why": "The monomial filter is inexpensive to verify and avoids packed indices. Its unresolved cost is precisely the simultaneous application of all projectors, not differentiation at one marker.",
    "compute": "Give each triple e a marker yₑ. Multiply one incident-marker sum per vertex, including xₑ only in the first vertex part. Over ZMod 3, prove that 1−(yₑ∂/∂yₑ)² retains just exponents zero and three in this product. Apply all filters and set the markers to one; check the four matching monomials of the complete 2×2×2 instance.",
    "progress_signal": "The formal identity preserves every weight exactly once. Further progress requires a polynomial-size shared circuit for the combined filter on a complete family; iterating the single-marker construction gives no such bound."
  }
]
