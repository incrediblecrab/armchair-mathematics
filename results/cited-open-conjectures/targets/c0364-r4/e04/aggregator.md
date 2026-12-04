[
  {
    "idea": "Finish the rank-six search in fiber dimensions 6–10, starting at dimension 6.",
    "why": "This has the highest payoff: an empty result closes rank six without a partition-size cutoff. Extending the reported enumeration one face at a time is cheaper than starting with a global integer projection.",
    "compute": "Off proper Horn equalities, enumerate minimal relative-interior boundaries on each remaining face up to symmetry. Retain the representatives and a certificate that their translates cover the face; stop each tableau count at four. An alternative exact test for unresolved faces is to project lexicographically ordered k-tuples of integral hives onto their common boundary, take S₃ minus S₄, and impose dimension at least six. For the ten internal coordinates this last condition is rational linear feasibility: for some span W of at most four inequality normals, one feasible hive has strict slack on every row with normal outside W.",
    "progress_signal": "Four tableaux at every minimal boundary, together with the covering certificate, excludes the face. For a surviving base-three boundary of dimension d≥6, output the partitions and exact counts: some M from 2 through 2d−2 must miss both laws, since each polynomial difference already vanishes at 0 and 1."
  },
  {
    "idea": "Join two straight shapes A and B by an isolated cell, and decide each candidate with one central LR coefficient.",
    "why": "This is a low-cost all-scale test, not just a doubling screen. Pieri exposes every possible source of excess multiplicity. Start with A and B of at most four rows and width six, skipping ranks already excluded.",
    "compute": "Stack A, the cell, and B from northeast to southwest in disjoint rows and columns as Ω/Δ. Choose τ of size |A|+|B|+1 with exactly three corner rows i,j,k, and require c(A,B;τ−e_r)=1 at each corner. At scale M, Pieri sums c(MA,MB;Mτ−Σ n_r e_r) over all nonnegative corner counts summing to M. Every summand is positive by hive addition. Compute C=c(3A,3B;3τ−e_i−e_j−e_k).",
    "progress_signal": "C≥2 certifies H(1)=3 and H(3)≥11 for (Δ,τ,Ω). If C=1, the quadratic law holds at every scale: any summand of multiplicity at least two would inject into a stretch of the central triple by adding corner hives until all three corner counts were equal, contradicting multiplicity-one stretching."
  },
  {
    "idea": "Transpose guaranteed base-three seeds before stretching, including the paired row-repetition test.",
    "why": "Conjugation preserves the premise but not the stretching operation. The Pieri family supplies unbounded conjugate ranks with only finitely many parameter values to test at each fixed scale.",
    "compute": "Take A=tℓ, B=(2t,t,t,t,0), C=A+(2t−m,t,t,t,m), where ℓ ends in zero and has k unit drops and no larger drops. Use (m,k)=(1,3) or (2,2), t≥m. For the conjugate triple compute c(R_M A,R_M B;R_M C), where R_M repeats every row M times. Test m≤t≤mM: beyond that endpoint a Weyl permutation crossing an unequal-part cut costs at least t+1, exceeding the maximum prefix deficit mM; the remaining terms are independent of t. Also test ℓ=(2,2,1,1,0), m=1: writing F(p,q)=c(pR_q A,pR_q B;pR_q C), both F(2,q) and F(p,2) start at three by the Pieri and base-two laws.",
    "progress_signal": "For each conjugate seed the only allowed pair (H(2),H(3)) is (5,7) or (6,10). In the paired test, F(2,2) selects the law for both axes, so F(2,3) and F(3,2) must both equal the selected third value."
  },
  {
    "idea": "Search one or two boxes off a top-block Horn equality by matching small-block counts before assembling full triples.",
    "why": "A proper equality is already excluded; positive slack couples the blocks. At slack one the base test is a product, and at slack two it is a two-term dot product. Both permit inexpensive joins of independently tabulated blocks.",
    "compute": "Use upper and lower block lengths three or four. Choose |A|+|B|−|C|=|c|−|a|−|b|=δ in {1,2}. Form λ=(T+A,a), μ=(T+B,b), ν=(2T+C,c), with T=δ+max(a₁,b₁,c₁) added to every upper entry as indicated. For ρ partitioning Mδ compute Uρ=Σξ c(MA,MB;ξ)c(MC,ρ;ξ) and Vρ=Ση c(Ma,Mb;η)c(η,ρ;Mc), restricting intermediate partitions to their respective block lengths. The block gap exceeds the transfer after the Weyl shift, so Cauchy expansion gives H(M)=Σρ UρVρ. Start with block parts at most four and retain every base dot product equal to three.",
    "progress_signal": "Evaluate the full dot product at 2 and then 3; a newly positive channel alone is not a mismatch. For a failing pair of counts, output the concatenated partitions, channel totals, and a direct LR count."
  },
  {
    "idea": "Translate the certified triangle by small supports of rigid Pieri triples.",
    "why": "One base enumeration and one rational containment test cover every positive multiplicity on a support. Try single generators before pairs and triples.",
    "compute": "Pad b=((5,3,3,1),(5,3,2,1),(9,4,4,3,3)) to rank seven. Use generators g=((1^p),(1^q),(2^j,1^(p+q−2j))) with 1≤p,q≤7 and max(0,p+q−7)≤j≤min(p,q). At b+Σg count base arrays. If exactly three survive, test the real polytope against both the affine hull and the three edge inequalities of their triangle using rational optimization.",
    "progress_signal": "An escaping point of denominator D gives an integral array beyond all binom(D+2,2) distinct D-fold sums. A fourth base array excludes every positive repetition by translation. Containment also excludes the whole support: after subtracting the unique Pieri arrays, an escape at multiplicities n_g could be mixed with a maximizing seed vertex at weight 1/max(n_g) to give an escape at unit multiplicities."
  },
  {
    "idea": "Screen seven-row nonribbons with two or three separated overlaps, or two adjacent overlaps, using one signed Kostka formula.",
    "why": "These searches differ only in the size of the Jacobi–Trudi determinants. Four, eight, or six exact terms per scale are cheaper than enumerating stretched skew tableaux, and the logged bounds on individual Kostka numbers do not bound their signed sum.",
    "compute": "Start with row lengths 1–4. Split the rows into singletons and either two or three adjacent pairs, or one block of three. Separate blocks in disjoint columns and vary valid overlaps inside each block. For nonrectangular content μ, sum sign(π)K(Mμ,w) over permutations acting within blocks, where w_i=M(ν_i−λ_{π(i)})+π(i)−i. Discard negative-index terms and compute Kostka numbers by horizontal-strip removal. Cache repeated contents and retain H(1)=3.",
    "progress_signal": "Record the signed terms at any failing scales. H(2) outside {5,6} settles a hit immediately; otherwise agreement with the selected law through M=15, including the known H(0)=1, certifies that rank-seven triple at all scales."
  },
  {
    "idea": "Choose row gaps backwards from three noncollinear base arrays and a stretched witness.",
    "why": "The componentwise smallest feasible gaps give an exact pruning rule: if they admit a fourth base array, no other gaps retaining the witnesses can remove it. This targets interacting rows rather than repeating the excluded two-letter example.",
    "compute": "Start with permutations of row lengths (t,t,1,1,1,u,v) and content (t+2,t+1,u,v), with 2≤t≤4 and 1≤v≤u≤t+1; also try content (t+2,t+1,2) when u=v=1. Enumerate ballot arrays with the required margins at scales 1 and D, starting with D=2. Set F_i(X)=max_k(Σ_{j≤k}X_{i+1,j}−Σ_{j<k}X_{i,j}). For a noncollinear base triple B and a stretched array Y distinct from its D-fold sums, set g_i=max(0,a_{i+1}−a_i,max_{X in B} F_i(X),ceil(F_i(Y)/D)). Recover λ from λ₇=0 and gaps g, set ν=λ+a, and retain exactly the base arrays satisfying F_i≤g_i.",
    "progress_signal": "If only B survives, output λ,μ,ν, the exhaustive base list, and Y. The binom(D+2,2) distinct base sums plus Y beat both laws at that scale."
  },
  {
    "idea": "Search specifically for collinear base triples by marking their midpoint.",
    "why": "Three collinear base arrays supply only five doubled sums, so one extra doubled array is inconclusive. A two-witness screen is cheaper than the full rank-seven support search and has an immediate certificate.",
    "compute": "First require that the only integral arrays at b are A−U,A,A+U, and that 2A±V are feasible at 2b, with U a fixed 2-by-2 margin-preserving move and V an independent signed move or sum of two moves. This is integer linear feasibility with a forbidden fourth array. For broader coverage write the tableau and slack equations as Az=Bb, z≥0. For each midpoint support S and j in S, compute Hilbert generators with t=1 in the cone imposing Ag=0, z±g≥0, g_j≥t≥0, z_i≥t on S and z_i=0 off S. The t=1 summand preserves the midpoint support and three distinct arrays under reduction.",
    "progress_signal": "The fast screen yields seven distinct doubled arrays. For a base-three marked generator compute the tangent cone {v:Av=0, v_i≥0 off S}. In dimension two a linear tangent cone certifies an interior midpoint and H(2)≥7; in dimension d≥3 exact counts through 2d−2 must exhibit a scale outside both laws."
  },
  {
    "idea": "Use Hilbert generators of scaled rank-six hives as a cutoff-free fallback for noncollinear failures.",
    "why": "This is complete for the noncollinear case, but computing new Hilbert bases at several scales is expensive. It avoids enumerating all residue combinations of an ordinary hive basis.",
    "compute": "For q=2 first, then through 10, compute the Hilbert basis of integral pairs (b,Z) with normalized hive Z of boundary qb. At each generator enumerate the base hives. If they are exactly three noncollinear points A,B,C, test Z against every iA+jB+kC with nonnegative i+j+k=q.",
    "progress_signal": "A miss supplies b, its three base hives, and the extra scaled hive. Completeness follows because a nonsplitting hive has a nonsplitting summand; saturation gives a complementary base hive for translation, and base counts one or two always split by their stretching laws. Scale 10 suffices by the rank-six degree bound."
  }
]
