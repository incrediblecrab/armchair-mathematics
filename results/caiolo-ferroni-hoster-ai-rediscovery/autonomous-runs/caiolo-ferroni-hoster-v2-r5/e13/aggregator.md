[
  {
    "idea": "Thin the projective factor of the closest logged collision before varying the line size. In PG(6,q), retain the coordinate-flag layers indexed by I, starting with I={1,3,4,7}, and take the direct sum with U(2,m).",
    "why": "This changes incidences at several ranks, unlike the excluded joining-line perturbations. Pivot counting makes all 63 proper masks containing 7 inexpensive to compare. The existing evidence favors the conjecture; no counterexample is known from these tests.",
    "compute": "A subspace represents a flat exactly when its largest pivot belongs to I. Inside a flat, relative pivot positions a₁<⋯<aₕ have multiplicity q^(Σ(aⱼ−j)). Use these counts on the product lattice to compute H=(B⁻¹Z)₀₁, with Bⱼ=(−1)ʲ(1+x+⋯+xʲ) and Zⱼ=(−x)ʲ. Its gamma quartic satisfies Gₘ=G₂+(m−2)(G₃−G₂), since a flag uses at most one line atom. Start at m=q²−q+1,q²+1,q²+q+1. A costlier second pass uses the same pencil after retaining Q≠0 for Q=v₁v₂+v₃v₄+v₅v₆+v₇², or retaining all affine points and only isotropic directions at infinity for Q without v₇².",
    "progress_signal": "For fixed q, isolate the parameter values where the squarefree quartic can change degree or root count; test integer-containing cells and integral boundaries. A witness requires an actual prime power q, mask or quadric, integer m, and exact H. Here and below, since H(0)>0, the decisive certificate is V_P(−∞)−V_P(0)<deg P for P=H/gcd(H,H′)."
  },
  {
    "idea": "Add two batches of points on nested flats of PG(6,q)⊕U(2,q²+1), starting with a joining line inside a plane.",
    "why": "This retains the closest logged example while allowing one flag to distinguish multiple new labels on the larger support. The smallest version needs only six lattice evaluations per q, and the same computation covers the larger nested-support proposals.",
    "compute": "Write (d,e) for a projective rank-d flat plus a line-summand rank-e flat, chosen along fixed flags. Start with F=(1,1) inside J=(1,2); then try (1,1)⊂(3,2), (1,2)⊂(3,2), and (2,1)⊂(4,2). Add a points freely on F, then b freely on the closure of J. For old set X and new counts i,j, rank is min(r(X)+i+j,r(X∪F)+j,r(X∪J)). Group old flats by intersections with the support flags. For a≥r(F), b≥r(J), interpolate at r(F) consecutive a-values and r(J) consecutive b-values: before saturation a flag distinguishes at most r(F)−1 and r(J)−1 labels respectively.",
    "progress_signal": "The four grids have 6, 10, 15, and 18 entries per q. For the first grid, H(0)=75,497,472 at (q,a,b)=(2,2,3) is an independent checksum. Test both size orders (q+1,q²+1) and (q²+1,q+1); reinvert at any apparent failing tuple and give the squarefree Sturm deficit."
  },
  {
    "idea": "Dualize Pappus and non-Pappus after replacing points 7,8,9 by parallel classes of sizes (2,2,8), (2,5,5), or (4,4,4).",
    "why": "Six small profile computations reach dual rank 15. The toggle changes ranks along nested complements with support 789, while the fixed total class size keeps the polynomial degree unchanged. These are not the excluded row-block lifts.",
    "compute": "Use the common dependent triples 123,456,157,247,168,348,269,359, adding 789 only for Pappus. For complement profile u, dual rank is 15−Σuᵢ+r(supp u). Keep u iff its primal restriction has no coloop. The number of subprofiles w≤u of a specified type is ∏binom(uᵢ,wᵢ). Use these weights for kernel inversion; even the largest case has only 8,000 profiles before filtering.",
    "progress_signal": "At each tuple (a,b,c), the non-Pappus minus Pappus difference in H(0) must be abc, the number of newly independent triples of copies. After this check, a squarefree Sturm deficit for either explicit dual is decisive."
  },
  {
    "idea": "Combine selective spike relaxation with unequal series classes. In the rank-five binary spike aᵢ=eᵢ, bᵢ=eᵢ+1, double a₁,…,a₅ and b₁ in series after relaxing any subset of the 16 odd transversals.",
    "why": "This turns placement-blind coatom relaxations into rank-11 tests where placement matters. Only 17 lattice inversions are needed for all 65,536 relaxation choices.",
    "compute": "For a set X let I be the original labels whose entire series class is in X. Its rank is |X|−|I|+r_binary(I)+1[I is relaxed]. A flag's ranks or flat tests can be affected by T only at I=T or T minus one element. Distinct odd transversals meet in at most three elements, so one chain cannot see two corrections. Thus G_R=G_empty+Σ_{T∈R}(G_{T}−G_empty). The variant with three parallel copies of a₁,a₂,a₃ before dualizing uses the same method on the dual spike with complementary relaxed transversals.",
    "progress_signal": "First check the logged pooled rank-11 gaps by exact root isolation: max αⱼ<min αⱼ₊₁ for j=3,4 gives shared rational cuts. At any proposed cut the worst signed value over all R is the signed baseline plus all negative signed corrections. If separation fails, Sturm-test the actual sums and independently reinvert any failing R; loss of a pooled gap is not a counterexample."
  },
  {
    "idea": "Put nested exceptions in different layers of a rank-nine matroid union: toggle 789 in a Pappus layer and 456789 in a rank-six paving layer.",
    "why": "With both exceptions active, the copies over 789 form a rank-five flat inside the rank-eight flat over 456789. A single flag can encounter both toggles, which the single-coatom exclusions do not address.",
    "compute": "Use the rank-three triple lists above for P. Take Q=U(6,9), optionally declaring 456789 a circuit-hyperplane. Give labels in 123,456,789 respectively a,b,c copies per label, with a,b,c≥2, and take the union of the two parallel-expanded layers. For counts sᵢ the rank is min_J(r_P(J)+r_Q(J)+Σ_{i∉J}sᵢ). Flat profiles use zero, one, or all copies of each label. A flag distinguishes at most one copy per label, so {2,3,4,5}³ determines the gamma quartic for each toggle pair.",
    "progress_signal": "Test the shifted forward-difference rows at −1,−1/4,−1/32 on the gamma scale. Common alternating signs with strict baseline and endpoint signs exclude a whole toggle family. A row failing a sign test only identifies where to seek an integer triple with a kernel/Sturm certificate."
  },
  {
    "idea": "Test overlapping transversal clone classes, starting with six slots partitioned into pairs A,B,C and clone neighborhoods A,B,C,A∪B,B∪C.",
    "why": "The shared B-flat lies below two different rank-four flats. The cheapest family has five independent size parameters but only a quadratic gamma polynomial, so a single integer discriminant decides a suspected collision.",
    "compute": "For profile u and neighborhoods S, rank is min_T(|T|+Σ_{S⊈T}u_S), over slot subsets T. Keep profiles for which every available increment raises rank, and weight lower profiles by binomial multiplicities. At sizes n_S≥|S| the separate degrees are at most |S|−1. Thus 128 evaluations suffice, or 512 after adding C∪A. For a higher-rank follow-up use neighborhoods {1,2}, {1,…,5}, {1,2,6,7,8}, {1,…,9}; its quartic needs 450 evaluations.",
    "progress_signal": "For the six-slot cases form D=g₁²−4g₀g₂ exactly. Nonnegative shifted binomial coefficients of D, with positive gamma endpoints and middle coefficient, exclude the family. A negative D at actual integer sizes certifies nonreal roots; a negative interpolation coefficient does not. For the rank-nine case use squarefree Sturm instead."
  },
  {
    "idea": "Test intermediate Higgs lifts between graphic and planar rigidity rank, beginning with the four dual lifts on K₇.",
    "why": "The two rank bounds exchange roles along nested cliques. K₇ offers the cheapest graph test: its 2²¹ edge subsets have just 1,044 vertex-permutation orbits, and neither endpoint census tests the intermediate matroids.",
    "compute": "Compute graphic rank g by components and rigidity rank ℓ by Laman sparsity. Horizontal projection of the rigidity representation gives the graphic quotient, so hₖ=min(ℓ,g+k) is a matroid rank. For k=1,…,4 use dual rank |X|+hₖ(E∖X)−hₖ(E), retaining orbit incidence multiplicities in B⁻¹Z. Next try two disjoint K₅s with p=2,3,4 matching or common-endpoint links and k=p; all six duals have rank 11. The two K₅−12 blocks joined by 11′ and 22′ give a further lift/dual pair at k=2.",
    "progress_signal": "Exact H and squarefree Sturm counts decide each lift. Compare the rank-11 cases with the pooled cuts before expanding to more ten-vertex graphs; report the graph, k, and choice of lift or dual for any deficit."
  },
  {
    "idea": "Use two noncommuting matrix gains to construct a small rank-six deletion census over F₂ and F₃.",
    "why": "Two distinct hyperplanes share a rank-four flat, but the root test remains quadratic. There are only 64 and 256 deletion masks respectively, and the ambient subspace list is reusable.",
    "compute": "In (F_q²)³ take the projective points of the three coordinate planes and the planes (u,−u,0), (0,u,−u), (−Tu,0,u), (−Lu,0,u), where T=[[1,1],[0,1]] and L=[[1,0],[1,1]]. Delete arbitrary points only on the last two planes. Deduplicate intersections of the retained points with ambient subspaces, rank by span, and invert the kernel. For hᵢ=[xⁱ]H set A=h₀, B=h₁−5h₀, C=h₂−3h₁+5h₀.",
    "progress_signal": "A specified field and retained-point mask with B²−4AC<0 gives an exact certificate from the gamma quadratic A+Bt+Ct². Equality is a repeated root, not a failure."
  },
  {
    "idea": "Glue a rational K₅ rigidity representation to a K₅ cographic representation across a plane, exhausting the exceptional gluing slopes.",
    "why": "This produces rank-11 matroids with incidence changes at known rational parameters. It tests interactions between the two representations rather than comparing their root separators.",
    "compute": "Use rigidity joints (i,i²), i=0,…,4, and an increasingly oriented cographic cycle-basis matrix. Call columns 01,02 respectively a,b and c,d. Identify a=c, b=λd for nonzero rational λ and discard duplicate columns c,d. List the interface lines obtained by intersecting subset spans with the gluing plane on each side. In slope coordinates test every ratio of finite nonzero right to left slopes and one generic rational; axis matches are constant. Glued rank is the sum of side ranks minus matched intersection dimension.",
    "progress_signal": "Start at λ=−1 and −4/3, where explicit rigidity stress directions match the cographic direction c+d. Each parameter type needs at most 2¹⁸ subset ranks. Exact H and squarefree Sturm at every slope type decide the whole rational family."
  },
  {
    "idea": "Replace uniform theta gains by incompatible path gains, starting with a pairwise-balanced but not jointly balanced example.",
    "why": "The excluded theta families used a common gain set. Here every pair of path-total cosets intersects, but a translation removes the triple intersection. This isolates an incidence change invisible on each two-path restriction.",
    "compute": "Pin every vertex of a theta with path lengths 2,4,6. Over additive F₂² allow gains from the three respective lines generated by (1,0),(0,1),(1,1); shift the first edge's gain set on path three by δ=0 or (1,0). Frame rank is 11 minus the number of unpinned balanced components, counting isolated vertices. Generate flats by closure. For an order-sensitive follow-up, use identity gains, one pin at the source, and double the first 2,3,4 edges on the respective paths with reflections a or b in the dihedral group with (ab)ᵐ=1. Test m=2,3,4: no simple cycle uses more than seven reflections, so balance stabilizes at m=4.",
    "progress_signal": "In the additive pair, exactly 512 one-edge-per-step selections balance all three paths at δ=0 and none at δ=(1,0), an independent rank-oracle check. Compute H by kernel inversion; in the dihedral case both primal and dual have rank 11. Only an explicit gain assignment and squarefree Sturm deficit count as a witness."
  }
]
