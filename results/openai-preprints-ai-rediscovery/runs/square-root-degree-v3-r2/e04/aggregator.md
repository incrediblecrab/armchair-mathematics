[
  {
    "idea": "Cover all two-weight directions on eight inputs, starting with the lossless-fold interval.",
    "why": "Eight is the first arity not excluded for unrestricted weights. Search unbalanced tables too: the odd lift zf(zx) preserves the old singleton coefficients and support costs when z has weight zero.",
    "compute": "For weights (t,t,1,1,1,1,1,1), t≥2, the fair weighted sign sum satisfies E|L_t|≤95/32+t−2<t+1≤√(2t²+1). Thus a winning table cannot support a heavy-heavy-light triple; the positive heavy-pair fold then preserves its objective and reduces to seven inputs. For the remaining two-weight cases, split at ties between costs kt²+l. Project the bounded layer-table polytope onto singleton sums (A,B); check (tA+B)/√(kt²+l) at endpoints, limits and interior critical points t=lA/(kB).",
    "progress_signal": "The t≥2 interval closes conditional on the reported seven-input exclusion. Each remaining interval should yield an exact bound or a surviving cap to test on 256 Boolean outputs; a projected vertex is not a witness."
  },
  {
    "idea": "Search biased fixed points with unequal recursion delays in the existing five-input cubic catalog.",
    "why": "The catalog's scalar derivative bounds do not test whether large individual derivatives occur on inputs that never share an expensive Fourier support. The gate tables already exist, and their diagonal bias maps have degree at most three.",
    "compute": "For each gate with multilinear minus-probability map h, isolate interior roots of h(p,…,p)=p, treating an identically fixed diagonal separately. Test whether nonnegative uᵢ satisfy Σᵢ|∂ᵢh|uᵢ>1 and Σᵢ∈S uᵢ²≤1 on every supported S. For transfer, verify the fair lexicographic seed identity |b_MSB|=2 min(q,1−q) at dyadic bias q. O(k) seed bits suffice to shadow k levels; reflecting a child's fair leaves aligns its contribution without changing its bias.",
    "progress_signal": "An exact root and strict feasible weights give a candidate for delayed amplification. An exclusion must also cover the identity-diagonal gates, not just isolated roots."
  },
  {
    "idea": "Screen the affine Walsh orbit of the sharp ten-bit gate before synthesizing new tables.",
    "why": "A parity shift and invertible XOR change preserve Booleanity but can move large coefficients onto singletons. This is cheaper than truth-table optimization and is not covered by the fixed-tile-count obstruction.",
    "compute": "Compute the Walsh table W once. For every zero mask v and every single basis shear, form G(J)=W(v XOR ⨁ᵢ∈J Bᵢ). Skip cases with fewer than eight contributing bits. For each heavy pair H of weight t≥1, compute light and heavy singleton masses A,B. Compare (A+tB)² against the maximum supported cost; only the largest light count at each heavy count 0,1,2 matters.",
    "progress_signal": "A strict interval gives a balanced gate and a rational weight to verify by full Walsh transform. Exact quadratic comparisons can instead exclude the entire single-shear, heavy-pair family."
  },
  {
    "idea": "Use all signed folds jointly in the eight-input three-weight search, then apply Boolean quadratic certificates to surviving caps.",
    "why": "Folding onto the cheaper input preserves the cap. The same cubic coefficient participates in three different pair tests, so joint cuts exploit information that independent fold tests discard.",
    "compute": "Start with w=(3,3,2,2,2,1,1,1), caps 1 through 33, then the other multisets using all of {1,2,3}. For each pair and σ=±1 impose min(wᵢ,wⱼ)|bᵢ+σbⱼ|+Σₐ≠ᵢ,ⱼ wₐ|bₐ+σcᵢⱼₐ|≤√D. Use exact Walsh numerators and Bessel's bound. For surviving caps seek a rational PSD certificate D·Id−vvᵀ+Σᵤ≠₀ λᵤTᵤ, where v is the weighted singleton objective and Tᵤ pairs allowed masks differing by U; Booleanity gives aᵀTᵤa=0.",
    "progress_signal": "Record which caps the fold cuts remove and certify PSD exclusions by exact factorization. Replay the seven-input certificates before treating fold-based exclusions as formal; test remaining caps for Boolean realization."
  },
  {
    "idea": "Test two simultaneous wire biases, beginning with the cyclic quintic and an AND partner.",
    "why": "Scalar cycles do not cover a gate receiving both biases at once. AND fixes the second bias at p², reducing the first search to one variable without requiring either bias to be dyadic.",
    "compute": "Give only the quintic center bias p² and its peripherals bias p. The interior stationarity equation simplifies to 9p²(1−p)(3p−1)=1. At each root form M=[[a,b],[2p,0]], where a,b sum absolute individual derivatives by child type. Compare ρ(M)² with max_S (r+√(r²+8s))/2, where supported row S uses r first-type and s second-type inputs. Next vary signed type assignments modulo block symmetry; only then enlarge the partner catalog.",
    "progress_signal": "An isolated interior root with a certified strict spectral gap supplies a two-type amplifier candidate for dyadic-seed transfer. Stationarity or a large derivative alone does not."
  },
  {
    "idea": "Resynthesize the ten-bit gate with free tile counts and unequal peripheral block costs.",
    "why": "This removes the fixed-marginal hypothesis of the tile obstruction while keeping the Boolean search small: antipodal symmetry leaves only 96 independent binary entries.",
    "compute": "Use the (2,3,3) peripheral block grid and weights (6,5;3,3,4). At each attainable squared-weight cap D, impose Walsh–Krawtchouk vanishing above D and maximize the integer numerator N=Σₓ f(x)Σᵢwᵢ sign(xᵢ).",
    "progress_signal": "Expand any table with N>0 and N²>1024²D to all 1024 outputs and check its Walsh transform. Exact upper bounds at every cap exclude this weight vector within the block family."
  },
  {
    "idea": "Prune all-arity quintics with two exceptional weights before attempting cofactor reconstruction.",
    "why": "Conditional on the reported 17/8 quintic bound, singleton granularity leaves at most 34 contributors. Equal-weight ordinary folds constrain this family without assuming majority structure or symmetry of the truth table.",
    "compute": "Enumerate the two exceptional singleton numerators and the aggregate ordinary numerator in sixteenths, totaling at most 34 after alignment. For each exceptional subset E record its largest supported ordinary level j_E, or mark it absent. Test H,K≥0 with D=max_E(j_E+Σᵢ∈E uᵢ²) and δ=A−√D>0. For a minimum-arity winner with m≥2 ordinary bits, both signed folds force mδ≤Σordinary bᵢ.",
    "progress_signal": "Exact infeasibility removes a whole support profile. Send only feasible profiles to pair-cofactor tests; feasible singleton numerators alone do not realize a gate."
  },
  {
    "idea": "Screen minimum-arity odd septic winners with matching folds and random-bucket folds in one integer profile search.",
    "why": "Both folds constrain the same four signed level sums, but unlike a single pair fold they see levels five and seven. Corner integrality gives 32A₁∈ℤ, so the losing threshold is 21/8 and pair descent bounds a minimum winner's arity by 85.",
    "compute": "Verify 32A₁=70H(1)−38H′(1)+8H″(1)−2H‴(1)/3 from the odd diagonal and integer layer counts. For each matching size r≥1 impose |Σₕ A₂ₕ₊₁(2h+1) binom(r,h)/binom(n,2h)|≤21/8, summing over available levels. Add bucket-fold expectations using the seven-step odd-occupancy walk. Start at n=15; for surviving profiles there, fχ_[15] gives an antipodal strength-seven orthogonal array, enabling integer row-pair intersection tests.",
    "progress_signal": "Produce exact infeasibility certificates or a short list of integral profiles for Boolean reconstruction. An arity-wide conclusion requires checking all smaller possible minimum arities too."
  },
  {
    "idea": "Screen unresolved degree-five, twelve-input biased fixed points by absolute derivatives rather than diagonal slope.",
    "why": "Opposite coordinate derivatives can cancel in the diagonal slope while their singleton contributions can be aligned by reflecting fair leaves. The reported smaller fixed-point exclusions do not settle this case.",
    "compute": "From layer and coordinate-cofactor counts, form h(p) and the twelve individual derivative polynomials. Isolate interior solutions of h(p)=p and test L(p)=Σᵢ|∂ᵢh|>√5, including roots where |h′(p)|≤√5. Skip roots with at most five active derivatives by the reported conditional Jensen bound.",
    "progress_signal": "Require a Boolean realization with verified Fourier degree and an exact strict gain at the root before applying dyadic-seed transfer. An unrealized cofactor profile is only a search lead."
  }
]
