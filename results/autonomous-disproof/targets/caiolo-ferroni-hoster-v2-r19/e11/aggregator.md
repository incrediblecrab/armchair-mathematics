[
  {
    "idea": "Dualize a Vámos matroid whose four pairs have been freely thickened into simple lines. Compare line sizes (10,2,2,2) and (2,2,10,2), then test all 165 labeled profiles with m_i≥2 and sum 16, modulo symmetry.",
    "why": "Best first test: moving the ten-point line from A to C changes the number of 12-point planes through it from three to two without changing any line size. These are realizable, nonrepresentable examples, and every profile needs at most 625 occupancy states.",
    "compute": "For complement counts y, set d(y)=min(4,Σ_i min(2,y_i)), except d=3 when exactly two blocks are occupied, both counts are at least two, and the block pair is not CD. The dual rank is 16−Σy_i−4+d(y); retain y iff every single-copy deletion preserves d. Solve QH*=R with transition weights ∏_i binom(y_i,v_i) for v≤y, Q_j=(−1)^j(1+x+⋯+x^j), and R_j=(−x)^j for rank gap j.",
    "progress_signal": "The seed constants must be 418 and 462, respectively. For every Sturm test below, extract Γ from H*=(1+x)^(r−1)Γ(x/(1+x)^2) and set S=Γ/gcd(Γ,Γ′). Report the parameters, integer Γ, and endpoint variations if V_S(−∞)−V_S(0)<deg S. The log favors the conjecture; no seed checksum or missed separator is a counterexample."
  },
  {
    "idea": "Dualize parallel expansions of rank-four pair-graph matroids. On pairs A,B,C,D exclude from the four-element bases exactly the pair-unions indexed by edges of a graph G. First use Vámos (all edges except CD), splitting ten copies as (a,10−a) on A versus C, 1≤a≤5. Then test all 64 graphs with pair weights (5,4),(2,1),(2,1),(1,1).",
    "why": "Unlike simple-line thickening, this varies the rank-one classes inside a heavy line while fixing its size. Distinct excluded four-sets intersect in at most two labels, so every graph gives an actual matroid. The first comparison needs at most 2,304 states.",
    "compute": "For the eight copy counts y let T=supp(y) and d(y)=min(4,|T|)−1{T is an excluded four-set}. Use dual rank n−Σy_i−4+d(y), the single-deletion flat test, and binomially weighted QH*=R.",
    "progress_signal": "At a=5 the Vámos constants are 278 for heavy A and 302 for heavy C. Test the full Γ, not just its dependence on the split; a Sturm deficit identifies the graph and multiplicities to report."
  },
  {
    "idea": "Introduce balanced cycles into rank-four coordinate-pair duals. Over Q use columns e_i−g e_j with gains 12:{1,…,10}, 13:{1}, 23:{1,1/2}, 14:{t,2t}, 24:{1}, for t=1,2,3. Test these before larger gain sweeps.",
    "why": "This isolates precisely what the generic matching search could not see. All three seeds have the same support counts and line-size histogram, but the two wings close triangles through 2, 1, or 0 common points of the ten-point line.",
    "compute": "For each complement Y count balanced graph components b(Y), including isolates; balance means every oriented cycle has gain product one. The dual rank is |E−Y|−b(Y). Enumerate dual flats by single deletions and solve QH*=R. Next add a 34 edge: over F₁₁ use all ten nonzero 12 gains and gains (1,1,1,t,s) on (13,23,14,24,34), starting with (t,s)=(1,1),(1,2),(2,2),(2,3). The same oracle handles parallel-weighted signed K₄.",
    "progress_signal": "The rational seeds must give Γ(0)=255,256,257 in that order. Compare their Eulerian separator signs, but require a square-free Sturm deficit to certify failure."
  },
  {
    "idea": "Track two marked spike elements jointly before dualizing. In the rank-six binary spike with legs {e_i,b_i=e_i+𝟙}, relax odd-shift transversals whose b₁,b₂ membership bits are equal, versus those whose bits differ. Replace b₁,b₂ by parallel classes of sizes 3,4.",
    "why": "Each choice relaxes 16 circuit-hyperplanes, eight through each mark. The single-port statistics studied in the log are identical, but the joint placement already changes the dual Möbius constant. There are only 20,480 complement occupancy vectors before filtering.",
    "compute": "For complement counts y, take the binary rank of supp(y) and add one exactly when that support is a relaxed transversal. Use dual rank 17−Σy_i−6+d(y), retain deletion-stable complements, and solve the weighted QH*=R recurrence. Both duals have rank 11.",
    "progress_signal": "Γ_equal(0)−Γ_unequal(0) must be 8(1+3·4−3−4)=48. Sturm-test both degree-at-most-five gamma polynomials; the constant difference alone only validates sensitivity to the two marks."
  },
  {
    "idea": "Bend a half-density affine slice into a quadratic level set. For odd primes q let S=F_q∖{−t²:t≠0}; retain columns (1,a,b,c,d) with d−ac−b²∈S. Start at q=3,5,7. As a second quadratic family at q=5, use ad−bc in the nonzero squares, then include zero.",
    "why": "The q=3 seed is cheap and has an explicit failure of plane spanning: on c=d=0 only b=0 survives. The straight slice d∈S has exactly the same density. The determinant variant changes whether the entire plane a=b=0 is present.",
    "compute": "Keep each affine subspace of F_q⁴ exactly when its retained points affinely span it; order these flats by inclusion and adjoin the empty flat. For this and the other rank-five searches, solve QH*=R at x=0,−1,1. Then Γ=A+Bz+Cz² with A=H*(0), C=H*(−1), B=(H*(1)−16A−C)/4.",
    "progress_signal": "Report the field, level set, integer (A,B,C), and B²−4AC. A negative value certifies failure; 4AC≤B²<8AC breaks only the stronger empirical margin. The determinant seeds have 240 and 385 points."
  },
  {
    "idea": "Glue spikes along a rank-two interface rather than a port. Over F₇ use sides with k=4,5 legs {e_i,e_i+u} in basis u,e₁,…,e_k, and h=Σe_i. Identify span(u,h) across sides by the identity or by g_λ(u)=h, g_λ(h)=u+λh.",
    "why": "The subsets can distinguish boundary lines, not merely whether a port is spanned. Leg permutations reduce the 18-element seed to 35·56=1,960 occupancy states before filtering.",
    "compute": "For side spans U,V and interfaces T_L,T_R, quotient rank is dim U+dim V−dim(g(U∩T_L)∩(V∩T_R)). Group each side by counts of empty, unshifted-only, shifted-only and doubled legs; count nested subsets with their multiplicities and solve QH*=R. A second seed uses the rank-six binary spike and five-rim wheel with columns f_i,f_i+f_(i+1): identify span(e₁,e₂) with span(f₁,f₂) by each of six maps and delete interface columns.",
    "progress_signal": "Of 512 combined one-per-leg transversals, exactly 126 should have rank eight for the identity and 64 for g₀. Both gluing constructions give rank nine; test their quartic gamma polynomials by Sturm."
  },
  {
    "idea": "Attach unequal leaves to two ports of a relaxed rank-six binary spike. At p=e₁ take a 2-sum with U(2,4); at q=e₂ take a 2-sum with the Fano plane. Compare relaxing odd transversals containing both ports or neither against relaxing those containing exactly one.",
    "why": "This tests joint port placement in the resulting matroid itself, rather than after parallel expansion and duality. It costs more than the copy experiment, but the four port-membership classes permit an exact reduction of the profile sweep.",
    "compute": "For central subset Z and leaf subsets Y_i, let D be the ports spanned by their respective Y_i. Use rank r_spike(Z∪D)+Σ_i r_leaf(Y_i)−|D|. Compute Γ by flat convolution. For a sweep, use nested rank-word counts: Z∪D stays nested and can encounter at most one relaxed transversal. Symmetry within each membership class then makes the baseline and four single-relaxation corrections sufficient for all 9⁴ count profiles.",
    "progress_signal": "The two seed constants should differ by 16. Test the old cuts −3,−1/3,−1/16 at the 16 profile corners to look for common separation; if separation is lost, Sturm-test the actual integer profiles."
  },
  {
    "idea": "Switch the constrained coordinate between affine layers at fixed density. At q=5 take I=T={0,1}; require b∈T when a∈I and c∈T otherwise, with d free. Next, at q=7 use T={0,1,2} and switch among b,c,d on consecutive a-blocks of sizes (5,1,1) versus (3,2,2).",
    "why": "The first seed retains a cheap one-dimensional fiber reduction without being the excluded planar lift. The three-way switch removes even that common free direction. Within each field the comparison preserves point count.",
    "compute": "For the two-way switch enumerate spanned affine base flats B in (a,b,c). Above B the flats are its cylinder and graphs of affine functions B→F_q. For B⊆C a fixed graph has q^(dim C−dim B) graph extensions and one cylinder extension; a cylinder has only the cylinder extension. Use those multiplicities in QH*=R. For the three-way switch enumerate spanned affine subspaces directly.",
    "progress_signal": "Compare the 250-point first seed to the aligned b∈T control, and the two 1,029-point three-way seeds to each other. Report the exact rank-five discriminant, distinguishing loss of the 8AC margin from B²<4AC."
  },
  {
    "idea": "Tilt affine fibers while fixing the entire line-size histogram. Over F₅ retain (1,a,b,c,λ_ab c+t) for a,b,t∈{0,1} and c∈F₅. In base order 00,01,10,11 compare slopes (0,1,2,4) and (0,0,1,1), then sweep the 125 profiles with λ₀₀=0.",
    "why": "Each profile has eight five-point lines and 700 two-point secants. Coplanarity changes while these line statistics do not, making this a controlled test of higher flat incidences rather than another density sweep.",
    "compute": "Enumerate spanned affine flats over F₅, solve the three rank-five QH*=R evaluations, and compare the resulting integer triples. Start with the two seeds before paying for the full sweep.",
    "progress_signal": "A change in (A,B,C) at fixed line histogram detects the intended incidence effect. Only a slope tuple with B²−4AC<0 is a counterexample."
  },
  {
    "idea": "Cross two affine cylinders with different free directions. Put D={0,…,k−1}²⊂F_p² and retain (1,u,v) for u,v∈F_p² when u∈D or v∈D. Use (p,k)=(2,1) as a checksum, then test (5,3) and (7,4).",
    "why": "The union has no common translation direction and the larger seeds approach half density. It is lower priority than the tilted and switched comparisons because it neither fixes the line histogram nor offers the one-fiber reduction.",
    "compute": "Enumerate spanned affine subspaces in F_p⁴ and use the three rank-five incidence evaluations to compute (A,B,C) exactly.",
    "progress_signal": "The control must give (9,136,79) and discriminant 15652. For a larger seed report (p,k,A,B,C,B²−4AC); only a negative last entry disproves the conjecture."
  }
]
