[
  {
    "idea": "Search non-cube zero-sum 25-blocks at (q,r,k)=(5,4,4). Start with the exceptional core in the log, writing i=u+8b. Change height b to a+db at u=6 and to b+1−d at u=7. Test d=2,3 with every a, then d=1 with a=2,3. Next test split fibres: use three terms at each unit Boolean prefix and four at each other nonzero prefix, with total height zero and heights h,h,h+1,h−1 in one four-term fibre.",
    "why": "This starts with only twelve twists of the most extension-resistant reported core. The twists and split fibres preserve the absence of a zero five, hence of a zero twenty, without remaining in an affine cube. In contrast, both proposed C₂₅⁴ lifts of the old 30-term sequence are already excluded: take 1+4 residual copies across its two lifts of site 1. All original five-packs remain available, and nineteen packs can cancel any carry because the reported one-term extension test implies that the old sequence has every 19-term sum.",
    "compute": "Tabulate indexed counts N_s^v(B) by length s and sum v. Grow an unrestricted extension T in sorted order, pruning when E=Σ_{j=0}^{|T|}Σ_v N_{5+j}^v(B)N_j^v(T)>0. By complementation inside B, E is exactly N₂₀(BT). Skip a core immediately if any deletion layer for 1≤j≤11 is full. Broaden to other zero-total height multisets only after the small seed families.",
    "progress_signal": "An avoiding nine-term extension beats the reported cube bound. Only eleven additions with E=0 certify failure. At length 36, independently check Σ_λ A_λ=31·binom(36,20), where A_λ counts projected zero twenties over each of the 156 functional directions."
  },
  {
    "idea": "Close the two remaining C₄⁵ bases analytically rather than searching length 39 or 43.",
    "why": "This gives an immediate exclusion conditional only on the reported 35-term base. Eight distinct binary labels in dimension five contain a zero-XOR four: translate one to zero, then the other seven columns have two independent dependencies. Without a zero-XOR four, all three nonzero combinations have weight at least five, but their total weight is at most fourteen. Ten labels suffice even with repetitions: absent a zero-XOR four, at most one label repeats and it occurs at most three times.",
    "compute": "Maximally pair equal parities and divide pair sums by two. At length 39, eight pairs give a zero four by a duplicate label or a zero eight by distinct labels. At length 43, ten pairs give a zero eight. Below these cutoffs at least 25 distinct singletons remain; their 300 pairs in 31 directions yield ten disjoint parallel pairs. Write their sums as δ+2b_i using one fixed lift of the direction; four zero-XOR labels b_i give a zero eight. Complete at 39 using the 31-term guarantee for 16 or the 35-term base for 20; complete at 43 using the 35-term base for 20.",
    "progress_signal": "No residual 39- or 43-term cases require enumeration. Replaying the 35-term base would make the conclusion unconditional: the C₃₂ length lift handles k=8 at 47 terms, and deleting a zero 16 propagates from k=9 onward."
  },
  {
    "idea": "Raise rank with exactly four outside terms at (4,7,7). Put a 45-term B in the zero layer of C₄⁶×C₄ and append three copies of (0,1) and one of (−t,1).",
    "why": "One computation tests every outside target t. The last coordinate forces a 28-term witness to use all four outsiders or none, so a missing inner target is decisive here, not merely failure of a restricted search.",
    "compute": "First test the 945 frame perturbations: start with seven copies at each of 0,e₁,…,e₅ and three at e₆; at each selected large site shift four copies by distinct 2e_j using its cyclic translate of a common four-set of directions. Compute N₂₈⁰(B) and the entire N₂₄^t(B) layer. Next grow a 32-term seed on six Boolean complementary pairs with endpoint multiplicities 3,3,3,3,2,2. Initially its missing 24-targets are negatives of missing eight-sums. Prune when a zero 28 appears or the last target disappears.",
    "progress_signal": "At inner length 45, retain B and any missing t only if N₂₈⁰(B)=0. The exact full-length certificate is N₂₈⁰(B)+N₂₄^t(B)=0."
  },
  {
    "idea": "Merge the ternary cap lifts into one height-hyperplane search. At (3,6,7), double sixteen sites of a 17-point cap in F₃⁵ and take the last once. Start with 0, the five units, all ten weight-two Boolean words and 11100. Then try two-layer caps or graphs (x,f(x)) over the four-bit cube with an extra site above one x. At (3,7,7), use eighteen sites (x,x²) over F₂₇, one single and seventeen doubled; start with Tr(x)∈{0,1} and singleton x=0.",
    "why": "A zero triple would complete to 21 in either instance by the C₉ length lift, so triple-free seeds target a necessary obstruction. The graph version also covers the proposed two-coordinate lift by exposing the coordinate that distinguishes the extra term first.",
    "compute": "For columns (1,p_i), enumerate kernel vectors u over F₃ using representatives 0,1,2. Retain exactly those with integer sum 21 and u_i≤m_i. For each height functional λ on the kernel, compute N₂₁=Σ_{retained u:λ(u)=0}∏_i binom(m_i,u_i). A spanning support in either rank gives kernel dimension eleven, so there are only 88,573 nonzero functional directions plus the zero functional per support.",
    "progress_signal": "If retained mask directions contain every direction of a two-dimensional subspace, discard the support: every height functional kills one. For an uncovered functional, recover explicit site heights on a kernel basis and replay the indexed count on the 33- or 35-term sequence."
  },
  {
    "idea": "Use linear carry constraints at (9,4,4). Take 21 zeros, six copies of each basis vector, and 23 lifts p_j+3h_j of ternary cap points. Start with twelve Boolean points, eleven doubled and one single, allowing different lifts of repeated projections.",
    "why": "The fixed terms give seven zero triples and two basis triples per coordinate. Their divided eight-triple sums miss exactly zero; their seven-triple sums miss exactly (2,2,2,2). These holes give cheap necessary equations on all lifts of a support at once.",
    "compute": "For every projected-zero subset J of size 12 or 15, require its divided lifted sum to be respectively zero or (1,1,1,1), including the integer carry from Σ_{j∈J}p_j. Solve over F₃. For each surviving assignment enumerate all indexed subsets J of all sizes. Let c_i be the least residue modulo nine of minus its lifted sum in coordinate i and z=36−|J|−Σ_i c_i. Sum binom(21,z)∏_i binom(6,c_i), with out-of-range binomials zero.",
    "progress_signal": "Inconsistency excludes a projected support without enumerating its lifts. A consistent system is only a filter; an explicit lift with the final integer sum zero certifies failure at length 68."
  },
  {
    "idea": "Merge the two-mark C₄⁷ constructions into one binary linear search at length 49. Mark two horizontal indices odd in the seventh coordinate. Start either with three copies per site on the two disjoint F₈ graphs (x,x³) and (x,x³+x²+x+1) plus a singleton, or with the doubled 32-block on p_x=(x₁,x₂,x₃,x₄,x₁x₂,x₃x₄) and seventeen additions.",
    "why": "Each horizontal 28-term witness imposes one linear equation on height bits, so testing a support does not require enumerating 2⁴⁹ colourings. The doubled seed can additionally be constrained to sum to zero; its Boolean projections already exclude a zero four within the seed.",
    "compute": "Write height i as b_i+2h_i with b_i the mark bit. For every horizontal zero 28-set I using an even number of marks, avoidance requires Σ_{i∈I}h_i=1+|I∩marks|/2 modulo two. Solve lazily: run unrestricted indexed subset DP on a current solution, extract a zero 28-set if one exists, and add its equation. For the doubled seed fix marked heights 1 and 3 and impose even total colour on its other terms.",
    "progress_signal": "Each extracted witness raises equation rank or proves inconsistency, giving at most 49 rank increases per support. A surviving colouring must have unrestricted N₂₈=0 on all 49 terms."
  },
  {
    "idea": "Test the finite four-free family at (4,8,9). In F₁₆ with primitive α and bit lift [·], set g_s(x)=([x],[x³+s]+2[a_s x⁷]) for s=0,1,α. Double every g₀(x) to form B; form R from every g₁(x) and the g_α(x) with x outside F₄.",
    "why": "There are only 4,096 parameter triples. The first four coordinates force a zero four to stay above one x, where the four available terms have nonzero parity sum. This avoids a decisive repair: after a zero four, the remaining 56 terms guarantee 32.",
    "compute": "The doubled 32-block B has sum zero. Precompute deletion tables for the 16 choices of B and addition tables for the 256 choices of R. Compute N₃₆=Σ_{j=0}^{24}Σ_v N_j^v(B)N_{j+4}^v(R), stopping at the first positive match when screening.",
    "progress_signal": "A full deletion layer discards all 256 completions of that B. Otherwise a parameter triple with disjoint matching layers for every j gives an exact zero at length 60."
  },
  {
    "idea": "Search just outside the twelve-heavy-site criterion at (8,6,6). Use seven copies at each site of 0,e₁,…,e₆ and seven further sites of capacities (7,7,7,5,5,5,5), with all fourteen parities distinct.",
    "why": "Only ten sites meet the heavy cutoff. Halving capacities yields 38 terms, below the reported 42-term C₄⁶ guarantee, but a single zero 24 there still excludes every lift of a mod-four support.",
    "compute": "Apply the halved-capacity test first. For a surviving mod-eight lift, enumerate the 663,552 additional-site count vectors x. Write s=Σ_j x_j, b_i=[−Σ_j x_jg_{ji}]₈ and b₀=[−s−Σ_i b_i]₈, using least residues. The frame counts are forced. Sum ∏_j binom(c_j,x_j)∏_{i=0}^6 binom(7,b_i) exactly when s+Σ_{i=0}^6 b_i=48.",
    "progress_signal": "A surviving mod-four support merits lift enumeration, not nomination. Only explicit extra sites with the forced-count sum zero at length 90 certify failure."
  },
  {
    "idea": "Try the larger two-layer search at (4,7,7) after the four-outsider test. In H=C₄⁶ form a 32-block B with two terms above each four-bit Boolean x, using two further coordinates of total sum zero. Choose seventeen d_i outside the 20-sum layer of B with Σ_i d_i=0, and append (−d_i,1).",
    "why": "This costs more because seventeen outsiders must be coordinated. Its advantage is that the seed and hole conditions eliminate two entire witness layers: zero outsiders by complementation with a four, and sixteen outsiders by the missing 20-sums.",
    "compute": "For E=(d_i), precompute the deletion layers of B of sizes 8,12,16. Grow E only on the allowed sites and prune any prefix with matching sums. Once |E|=17 and ΣE=0, the unrestricted count is N₂₈=Σ_{j∈{4,8,12}}Σ_v N_{4+j}^v(B)N_j^{−v}(E).",
    "progress_signal": "Discard a seed if its holes admit no zero-sum 17-term multiset. Only an explicit B,E passing all three remaining layers gives a threshold certificate; none is reported."
  }
]
