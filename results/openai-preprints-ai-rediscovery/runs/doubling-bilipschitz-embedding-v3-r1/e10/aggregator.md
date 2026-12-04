[
  {
    "idea": "Compute the routed-demand obstruction by sign-dependent transport on the sparse test graph.",
    "why": "This gives a finite optimization directly tied to `answer_notP`. The order of optimization matters: a fixed routing can fail even when every sign pattern has a cheap route.",
    "compute": "Give each T=1 test edge its source length. Use sparse-test transfer to prove d ≤ d_G ≤ 5d/4 for the shortest-path metric. Normalize Σᵢwᵢd(pᵢ,qᵢ)=1. For each sign vector σ, solve minimum-cost flow with imbalance Σᵢσᵢwᵢ(δ_{pᵢ}−δ_{qᵢ}); the maximum of these minima is M_G by transport duality, with M ≤ M_G ≤ 5M/4. As a check, apply the real Grothendieck inequality to the edge-by-demand matrix of any fixed unit flows: their worst signed superposition costs at least 1/K_G.",
    "progress_signal": "A certified upper bound M_G < 1/j² rules out a (j,j) chart for that instance. Negation requires such certificates for unbounded j at one doubling bound; sampling signs does not certify the maximum."
  },
  {
    "idea": "Settle the planar squared-chart subclass by counting empty grid cells.",
    "why": "This has a short finite first step and avoids the proposed density-point blow-up. It uses both squared-chart inequalities, not just planar packing.",
    "compute": "Suppose d ≤ ‖Δu‖² ≤ Ld in the plane. Subdivide a square into m×m half-open cells, with m > 5L+4. If one row is full, select one site per cell in order. In cell-width units the squared endpoint chord is at least (m−2)², while the sum of squared successive chords is at most 5(m−1). The source triangle inequality would give (m−2)² ≤ 5L(m−1). Thus at least one child is empty, and iteration gives a source-ball covering exponent α = log(m²−1)/(2 log m) < 1.",
    "progress_signal": "Turn the covering estimate into a uniform chart: a chain crossing distance R in steps ≤ δR supplies order 1/δ separated first passages, contradicting the O_L(δ^(−α)) cover for small δ. The minimum possible maximum step is then a comparable doubling ultrametric; apply Assouad to its square. This would establish a subclass, not reduce arbitrary squared charts to the plane."
  },
  {
    "idea": "Repair squared charts with ordered gaps, and test coordinate reuse by difference constraints.",
    "why": "This gives an exact nonpolynomial repair in one chart dimension and a cheap feasibility test in higher dimensions. It does not retry the polynomial repairs excluded by the log.",
    "compute": "On a coordinatewise monotone chain, let g accumulate the squared Euclidean lengths of consecutive chart steps. For every chain pair, d ≤ |Δg| ≤ ‖Δu‖² ≤ Ld: the lower bound is the source triangle inequality, and the step vectors have nonnegative pairwise inner products. To reuse a scalar across chains A,B, set C_AB = min_{x∈A,y∈B}(K d(x,y)+g_A(x)−g_B(y)). Joint K-Lipschitz shifts exist exactly when t_B−t_A ≤ C_AB has no negative cycle. On full products, one squared-gap coordinate per axis instead gives d ≤ ‖Δg‖₁ ≤ Ld by walking through consecutive levels.",
    "progress_signal": "Cover all sparse lower tests with a number of feasible chain colors bounded in terms of b, at K bounded in terms of b. A negative cycle rejects only the proposed grouping and identifies the chains that need separating."
  },
  {
    "idea": "Screen nonlaminar prism obstructions with a spectral overlap certificate for their endpoint demands.",
    "why": "One finite optimization subsumes the orthogonal-prism proposals and allows oblique crossings. It uses volume overlap, so isolated crossings receive no spurious credit.",
    "compute": "For axial lengths L_A, unit axes v_A and transverse radii ≤ εL_A, normalize Σ_A c_A|A|=1 and assign demand weights c_A|A|/L_A. On each arrangement cell C impose Σ_{A⊇C} c_A v_Av_Aᵀ ⪯ s_C I and minimize B=Σ_C |C|s_C. Prove M ≤ 2ε+√B by extending a scalar potential, averaging its derivative along parallel fibers and applying Cauchy–Schwarz. Calibrate with two equal-volume prisms of volume V, overlap W and angle θ: equal normalized weights give B=1−W(1−|cos θ|)/(2V).",
    "progress_signal": "A rational arrangement with certified 2ε+√B < 1/j² and independently bounded endpoint doubling excludes a (j,j) chart. Check cheap endpoint escapes before optimizing large arrangements; the log already limits laminar constructions."
  },
  {
    "idea": "Compress nonmonotone cyclic orbits on nets of offsets, with a separate one-annulus test.",
    "why": "One tested offset controls every translate. Nonnegative character reweighting preserves the triangle inequality and requires neither a monotone generator nor separated subgroup cosets.",
    "compute": "For H occupied dyadic shells, test an r/8-net of at most b⁵ offsets in each shell [r,2r). Conic Carathéodory retains at most Hb⁵ characters matching squared distances on all tests. For the new distance ρ′, the maximum ratio U satisfies U ≤ 9/8+U/8 by snapping to a test, giving 5ρ/7 ≤ ρ′ ≤ 9ρ/7. For one ball B_r, instead match its bᵐ cover centers and the sum of ρ² on B_{2u}, u=2^(−m)r. Averaging the triangle inequality squared over B_u gives sup_{h∈B_u}ρ′(h) ≤ 4√b·u and hence error ≤ (1+4√b)u on B_r.",
    "progress_signal": "The all-shell construction isolates H as the remaining dimension loss; the one-ball construction removes H only locally. Progress is a fold with a uniform upper stretch on small offsets, not just accurate annular fits."
  },
  {
    "idea": "Fold full Hilbert products of monotone dyadic cyclic factors by coloring their distance ranges.",
    "why": "This extends the logged single-factor result to unbounded factor count. Full products supply the mixed vertices that deleted-grid arguments lack.",
    "compute": "For normalized factor charts of distortion D, color the intervals [aᵢ,4D·diamᵢ], where aᵢ is the minimum positive distance. If q intervals contain s, choose in each factor a pair at distance in [s/(4D),s], using monotonicity and the bound aᵢ on successive distance changes. A binary code of minimum Hamming distance > q/4 gives 2^q / Σ_{h≤q/4} binom(q,h) ≤ b^⌈log₂(32D)⌉ by packing its mixed vertices. This bounds interval multiplicity. Within each color, nonzero image increments decay by factors of at least four, so sum the factor charts in shared coordinates.",
    "progress_signal": "Derive dimension and distortion depending only on b, not the number of factors. For a nonproduct cyclic orbit, use this packing argument only after certifying a mixed code, for example by bounding the Gram matrix of the increments and their pairwise mixed Fourier differences."
  },
  {
    "idea": "Use squared-chart routing graphs to separate upper-stretch control from sparse lower tests.",
    "why": "This targets the full positive direction without demanding that independently chosen separator charts agree. The routing lemma is inexpensive; bounded-width test coverage is the substantive risk.",
    "compute": "On each finite chart subset join two sites when their closed diameter ball contains no third site. For a missing edge xy, a third site z gives ‖x−z‖²+‖z−y‖² ≤ ‖x−y‖² with both chords strictly shorter. Induct on chord length. If this routing graph plus its assigned tests has treewidth k, copy the exact source bag distances in ℝᵏ and glue the bags. Routing gives upper stretch L throughout the subset, so Kirszbraun extends its chart without increasing that bound.",
    "progress_signal": "Find q subsets covering the sparse tests with augmented treewidth ≤ k, where q,k depend only on b. Sparse transfer for the maximum block distance followed by concatenation would give dimension qk and distortion at most 4L√q/3. Treewidth of the routing graph before adding tests is not enough."
  },
  {
    "idea": "Extract a heavy cyclic character, but recurse only on a residual metric certified against an intrinsic quotient.",
    "why": "The heavy-character test is cheap and unconditional. Quotient comparison supplies a checkable recursion step without assuming that deleting a Fourier coordinate preserves doubling.",
    "compute": "Merge conjugate nontrivial weights and put W=Σw. For uniform t, Z=ρ(t)² has mean 2W. Markov and one doubling cover give probability at least 1/(2b) to Z < W, while character orthogonality gives Var Z ≤ 4Σw². Hence W² ≤ 8bΣw² and max w ≥ W/(8b). Test peeling on ℤ/q² with normalized weights supported on r≡1 mod q and p₁,p_{1+q} ≥ θ. For the difference-frequency metric σ on ℤ/q and the minimum-lift quotient δ, prove σ/C ≤ δ ≤ Cσ, C=1+1/√θ, using an arbitrary lift for the first bound and a centered lift for the second.",
    "progress_signal": "Identify a checkable packet condition that permits repeated peeling with bounded total loss. One heavy character alone implies neither the packet condition nor a doubling bound for its residual."
  },
  {
    "idea": "Glue piece charts over a charted spine by subtracting each piece’s own extension.",
    "why": "This avoids the separator-alignment obstruction. It has a quantitative first test: across distinct pieces, the larger height H above the spine must satisfy H ≤ C d(x,y).",
    "compute": "For projection π and a piece chart fᵢ of stretches [1,D], use gᵢ(x)=fᵢ(x)−Fᵢ(πx) with its own Kirszbraun extension Fᵢ. Then ‖gᵢ(x)‖ ≤ D h(x), and within a piece d ≤ ‖Δgᵢ‖+D‖Δπ‖. For a cross-piece pair not separated by projection or height, choose r ≤ H < 2r. Color an r/(16C)-net of the height band [r/2,2r] so centers within 10r differ. Verify that radius-r/(4C) distance bumps distinguish the pair by ≥ 3r/(16C), and that taking maxima in scale classes modulo four retains the gap.",
    "progress_signal": "Obtain a chart bound independent of the number of pieces, under the explicit projection-chart and height-separation hypotheses. Applying it to P still requires finding such decompositions in arbitrary hard cores."
  },
  {
    "idea": "Strengthen the endpoint escape filter to chain exponents just above one.",
    "why": "This is a low-cost rejection test for proposed routed obstructions, not an obstruction itself. Unlike a shortcut somewhere in the set, it locates shortcuts near endpoints carrying demand mass.",
    "compute": "First finish the unchecked colored-cut lemma at p=2. Then use chain cost Q_p=inf Σd(step)^p and cuts truncated at h with increments bounded by min(h,d^p/h^(p−1)). The dyadic sum is ≤ C_p d for C_p=2+1/(1−2^(1−p)). Check the resulting bound Σwd·max(R_p(x),R_p(y)) ≤ 2b⁶C_p M, where R_p is the escape cost to distance h/8 divided by h^p and capped at one.",
    "progress_signal": "For R_p(x) ≤ δ < 1 on a finite instance, stopping an optimal chain at first exit gives a shortcut ratio ≥ 1/(8δ^(1/p)) inside radius (1/8+δ^(1/p))h. The next meaningful test is whether its sampled chord aligns with the demand at comparable length; cheap escape alone also occurs on line grids."
  }
]
