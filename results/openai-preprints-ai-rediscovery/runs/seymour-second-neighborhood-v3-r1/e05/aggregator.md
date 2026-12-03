[
  {
    "idea": "Pair forward and reverse deletion duals against the exact inverse B to test private two-step witnesses.",
    "why": "This uses MB=BM=I, which the singleton-cut diagnostic showed cannot be replaced by local inequalities. The cheapest case needs only two independent rational feasibility checks.",
    "compute": "Delete d. Let A be the principal submatrix of M and N=A+L the actual deletion matrix, so L records sole witnesses through d. Take yᵀN≤0 and Nx≤0 with x,y≥0, extend both by zero, and set a=(yᵀM)_d, b=(Mx)_d. Expand the nonnegative product (a e_dᵀ−yᵀM)B(b e_d−Mx) to prove ab B_dd ≥ yᵀLx.",
    "progress_signal": "If det A=0, then B_dd=0. At any entry L_ij=1, feasible deletion duals with y_i=1 and x_j=1 exclude the template from vertex-minimal obstructions. For nonsingular A the same calculation gives a quantitative bound rather than a pass/fail support test."
  },
  {
    "idea": "Pool vertex-deletion and common-head pruning duals in one exact gluing problem.",
    "why": "Both operations give full-graph residuals nonpositive away from one head. A paired pruning can contribute a residual unavailable from its singleton prunings because a second neighbor can lose both witnesses at once.",
    "compute": "For each chosen deletion or pruning p give its dual yᵖ a separate nonnegative variable vector, zero-extending vertex deletions. Impose the corresponding dual inequalities, total mass one, and Σₚ(yᵖ)ᵀM≤0. Compare deletion-only and pooled certificates on the unresolved samples, computing each paired matrix directly. A cheap support test comes first: under Mx>0, residuals for k distinct heads, restricted to those heads and column-scaled by x, are strictly row-diagonally dominant. Thus k duals supported on fewer than k vertices are already impossible.",
    "progress_signal": "An explicit rational mixture, or a support-dependence certificate, on a previously unresolved graph. If one nonzero row is available for every head and exact gluing is infeasible, use the deletion minimum principle to extract and check positive gap weights rather than reporting a failed search."
  },
  {
    "idea": "Minimize obstruction order but maximize arc count, then test both insertions of each missing edge.",
    "why": "Vertex minimality still gives B=M⁻¹≥0. Arc maximality forbids either insertion from preserving a witness; this yields new tests without assuming the arc-minimal pruning cuts also hold.",
    "compute": "For insertion u→v let K=F_v∖(F_u∪S_u), L={i:i→u and v∉F_i∪S_i}, and c=1+1[v∈S_u]. Verify N−M=(c e_u−1_L)e_vᵀ−e_u1_Kᵀ. Normalize x_v=1 and write Mx=1_L+h. With a=1−B(v,L) and t=c−B(K,L), prove a common strict witness exists iff a>0 and some j has t B_vj+a(1[j=u]−B(K,j))>0. Here B(K,L) is a rectangle sum.",
    "progress_signal": "Start with L empty: forbidden insertion forces B(K,j)≥c B_vj+1[j=u] for every j. Empty K is impossible, and singleton K forces a strict row-sum comparison. A cycle of these comparisons excludes a template without solving for B."
  },
  {
    "idea": "For three cyclic layers, test column sums first and reduce the remaining deletion-mixture search to one determinant.",
    "why": "The proposed one-doubleton pilot already has an all-prime candidate certificate requiring no enumeration. For harder profiles, the determinant retains exact offset unions and accounts for mixtures that no single cycle detects.",
    "compute": "With no internal arcs, |A₀₁|=2 and the other five widths one, verify Q₀₀,Q₁₁≤−2 and Q₂₂≤−1 from return paths. The routes 0→1→2 and 2→0→1 give Q₀₂,Q₂₁≤0; bounding the remaining entries by their direct widths gives 1ᵀQ≤0. For remaining profiles form R=YQ from three lifted deletion duals. If no row certifies, set T_ii=0 and T_ij=−R_ij/R_ii. Prove gluing iff det(I−T)≤0: the determinant is one minus the three reciprocal-pair products and the two directed-triangle products.",
    "progress_signal": "A Lean dual for the one-doubleton family at every prime. On a harder concrete profile, a nonpositive determinant gives a rational mixture; a positive determinant gives R⁻¹≥0 in this three-row case, so check the candidate counterexample weights Q⁻¹1=R⁻¹Y1."
  },
  {
    "idea": "Exclude one-sided modules by concentrating their weight at one representative.",
    "why": "This low-cost reduction needs only vertex minimality, not an inverse calculation. Identical incoming adjacency from outside the block suffices; identical outgoing adjacency is not required.",
    "compute": "Let K be proper with at least two vertices and uniform external incoming adjacency. Choose t with nonpositive weighted gap in G[K], delete K∖{t}, and put all of K's weight at t. An outsider with no first neighbor in K reaches either all or none of K in two steps, since its intermediate must be outside K. Prove outside gaps cannot decrease and the new gap at t is at least g_G(t)−g_G[K](t).",
    "progress_signal": "A smaller positive-weight obstruction whenever such K exists. Apply reversal at minimum order to exclude the common-external-outneighbors case as well."
  },
  {
    "idea": "Rule out singleton clone blocks before attempting discrepancy-based halving.",
    "why": "The inverse cuts give a checkable structural gain even if no useful signing theorem follows: once every block has at least two clones, deleting one clone from any selection of blocks loses no intermediate block.",
    "compute": "Prove B1>1 coordinatewise. Three predecessors contribute at least 3/2. Of two predecessors, at least one lacks an alternative two-step route and contributes at least 1, in addition to the other's 1/2. With one predecessor i, a row sum ≤1 forces row j of B to equal e_iᵀ; BM=I then says i has sole successor j and no exact second, forcing j to be a sink. Zero predecessors contradict (BM)_jj=1.",
    "progress_signal": "For minimum-mass integer counts x and g=Mx≥1, obtain x=Bg≥2 coordinatewise by integrality. Then every nonempty T must have some i with (M1_T)_i≥g_i. A halving argument still needs an actual signing on the odd coordinates satisfying Mε≥2·1−g; positivity of the rounded counts alone is not enough."
  },
  {
    "idea": "Use a deletion circulation to select a redundant incoming arc and a bypass of that same arc.",
    "why": "This targets the partner-selection problem in mixed pruning. It is conditional: vertex minimality supplies a deletion dual, not necessarily one that is the margin of a circulation.",
    "compute": "At a minimum-weight vertex d put I={i:i→d}. For a deletion circulation f with nonzero dual margins y, let K_i be the old exact seconds of i reached only through d. Prove 0<yᵀMw≤w_d f(I,I)−Σ_{i∈I} y_i w(K_i): flow entering I from outside I originates at exact-second predecessors of d. Every nonempty K_i costs at least w_d.",
    "progress_signal": "A positive-flow arc i→k inside I with K_i empty, giving the specific pair i→d, k→d to prune. Test whether k is dirty and whether the pair has joint exterior losses before applying the private-pool ratio test; all-clean pairs are already accounted for."
  },
  {
    "idea": "Test incomplete block interfaces by a columnwise dual-lifting LP.",
    "why": "A single sufficient condition covers both balanced predecessor-mass interfaces and dense interfaces that preserve every quotient second-neighbor witness. Neither clones nor translation symmetry are necessary.",
    "compute": "For an oriented quotient with blocks H_i and signed matrix M_Q, seek z_i≥0 supported on H_i with positive mass and z_iᵀM evaluated at w at most (M_Q)_ij for every w∈H_j. Then a quotient dual q lifts to Σ_i q_i z_i. For a combinatorial first case, check that every quotient exact-second pair has a route i→k→j on which the missing arcs from the source into H_k and from H_k to the target total less than |H_k|.",
    "progress_signal": "An explicit partition and rational block vectors certifying a graph with incomplete interfaces. The missing-arc bound has a sharp witness-preservation control: two complementary omissions can destroy a route through a block of size two."
  },
  {
    "idea": "Classify remaining bounded-width layer families by collision patterns rather than repeating prime-by-prime searches.",
    "why": "This is more expensive than the column-sum and determinant filters, but one certificate per surviving Q covers all realizations of that pattern, including nonuniform blow-ups.",
    "compute": "Start with a mixed width-{1,2} profile not discharged by the column bounds. Normalize two layer origins, then encode collisions among direct offsets and two-step sums as linear equalities, and noncollisions and orientation as disequalities. Compute exceptional primes from the actual minors. At other primes, check whether any forbidden hyperplane contains the equality space; if none does and the prime exceeds the number of disequalities, a union bound proves realizability.",
    "progress_signal": "A finite list of realizable Q matrices with an exact dual for each, or a realizing prime and positive integer weights with Qx>0. This avoids assuming a numerical cutoff before checking the collision forms for the chosen profile."
  }
]
