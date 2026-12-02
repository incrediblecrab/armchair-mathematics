[
  {
    "idea": "Change the lattice of the negative six-dimensional hull P from the log. Test Q_C=conv((2P,−1),(0,1)) in M_C×Z, where M_C={x∈Z⁶:x mod 2∈C} and C runs over the 2,825 binary subspaces.",
    "why": "Best first scan: every Q_C is reflexive, a negative coefficient is known to survive some lattice changes, and one residue table serves the entire family. The known C=span(e₄) case is an obstructed control, not a candidate.",
    "compute": "Tabulate jP by residue modulo 2 for j=0,…,6. Then L(k)=Σ_{j=0}^{2k}|jP∩M_C| through k=3 determines every γ for d=s=7. Throughout the searches, use h_i=Σ_{j=0}^i(−1)^j binom(d+1,j)L(i−j), then γ_i=h_i−Σ_{a<i}binom(s−2a,i−a)γ_a.",
    "progress_signal": "A negative C that breaks every symmetry copy of the old forced clique and passes the remaining forced-clique lattice-index tests. The common final certificate is the explicit parameter, exact palindromic h* and negative γ entry, and rational heights on all lattice points whose maximal lower cells are unit simplices in the stated lattice and are exactly the maximal edge cliques. No logged case has this certificate."
  },
  {
    "idea": "Merge the binary-height lifts of the negative Fano hull. First test lifts that preserve h*; then test the 4,096 two-layer assignments that repair the specified volume-five clique without necessarily preserving h*.",
    "why": "The first branch searches for a triangulation with the negative sign already secured. The second branch trades that guarantee for a proved repair of one lattice-index defect. Neither repair should be inferred from the other.",
    "compute": "For R=P or P⊕H₇₈, color the rays 0/1 and add (0,0),(0,1) to the lifted hull. Interpolate the colors as f on facet cones. Test convexity of f and g−f for gauge g by exact facet inequalities. If both pass, integer fiber lengths give L_Q(k)=Σ_{j=0}^k L_R(j), so h*_Q=h*_R. Separately, omit the two center points, fix heights of e₅,e₆,v to 1,0,0, and color the twelve hexagon vertices freely. For color hulls A₀,A₁ count actual lattice points in (k−j)A₀+jA₁ and sum over j=0,…,k through the lifted dimension.",
    "progress_signal": "In the preserving branch, a coloring with γ₃=−4 or γ₄=−8 and no remaining forced obstruction. In the two-layer branch, require palindromicity and a negative entry before examining liftings; reject nonquadratic layer faces first."
  },
  {
    "idea": "Splice the planar matching prisms C₄×K₂ and C₆×K₂ through q repetitions of the adjacent gates 12,23, starting at q=1,…,8. Remove opposite-color splice vertices and preserve planar lane order.",
    "why": "Best low-cost search with both geometric hypotheses secured independently of the sign. The all-ones flow certifies index three, and pinned planar face heights give a regular unimodular flag alcove triangulation. The logged planar tubes did not test these gate-weighted endpoints.",
    "compute": "On ordered triples of sum k, let F_m(k,u) count prism edge labelings with vertex sums k and splice tuple u. Let T_B(u,v)=1 when the states agree off gate B, and zero otherwise. Compute L(k)=F₄ᵀ(T₁₂T₂₃)^qF₆ through k=4+q, using d=10+2q and s=d−2.",
    "progress_signal": "Any negative entry, including a middle one, merits immediate certification. Record q, the exact counts, and the face-height lifting Σ_{i<j}(y_i−y_j)² with the outer face pinned to zero; its interpolation breaks along the integral difference hyperplanes."
  },
  {
    "idea": "Merge the root-hull detour variants. Start with o→a→b→o and n bidirected triangles {o,c_i,d_i}. In each block add a nonempty selection of o→c_i→b, a→z_i→o, b→c_i→a, testing the shared-port and split-port choices z_i=c_i,d_i.",
    "why": "The parent has γ-polynomial (1+2u)ⁿ(1−u). A replacement two-arc route gives a midpoint identity that destroys a specific mandatory edge. The one-block near miss reached zero, so start at n=2, then n=3, quotienting by block permutations before trying n=4.",
    "compute": "Use arc vectors in the sum-zero lattice. Strong connectivity and the integral pinned polar give s=d=2n+2. Count the k-fold sumset of the arcs and zero through k=n+1: central boundary coning is unimodular because each full-rank arc basis is a spanning tree.",
    "progress_signal": "A detoured hull that retains a negative γ and passes all forced-clique saturation tests. The central triangulation justifies the count; it is not itself a flag certificate."
  },
  {
    "idea": "Apply exact piecewise-linear bends to Q=P⊕[−1,1]², but prune walls that strictly cross a primitive edge rather than prioritizing them.",
    "why": "A convex lattice image under T(x)=x+max(0,u·x)w, u·w=0, retains γ₄=−16 by homogeneous lattice bijection. There is a cheap geometric exclusion: the two halves of a strictly crossed primitive edge remain locally edges on their open sides. In a convex image they meet noncollinearly at a new vertex, which is not a lattice point.",
    "compute": "Test nonzero u∈{−1,0,1}⁸ and w a signed coordinate vector or coordinate difference perpendicular to u. For surviving walls form R=conv(T(Q∩Z⁸)); verify on both closed halfspaces by rational vertex comparison that R equals T(Q). Apply the same test to a second bend of an accepted image.",
    "progress_signal": "A verified convex lattice image that actually loses the old forced-clique obstruction. An unchanged negative Ehrhart numerator, or just taking the convex hull of transformed points, is not progress by itself."
  },
  {
    "idea": "Scan ternary lattice codes on three free-summed five-dimensional Fano simplices. Split each six-coordinate block into two triples and constrain the six triple sums modulo three to a code D in the coordinate-sum-zero hyperplane.",
    "why": "This changes the lattice on the obstructing faces themselves and has a particularly cheap whole-family sign test: three reusable block tables replace enumeration in dimension fifteen.",
    "compute": "Use the hull of coordinate-vector classes modulo block constants, in the lattice of classes [y/3] satisfying the code checks. Start with D=span(101010,011001) over F₃, then vary D. For residues c∈{0,1,2}¹⁸ with triple sums in D, sum t^{Σc_i/3}∏_B(1+t+⋯+t^{z_B−1}), where z_B counts zeros in block B and a zero-free block contributes zero. This is h* by block-minimum normalization. Contract tables of only 3⁶ assignments per block and expand at s=15.",
    "progress_signal": "A negative code whose degree-one points span the defining lattice and whose primitive-edge cliques are saturated. Both checks are cheaper than enumerating regular triangulations."
  },
  {
    "idea": "Attach opposite interval bundles to distinct edges of the triangle tree 012,013,024,125. Start with E=03, F=24 and p=1, q=5: use p intervals [0,x_E] and q intervals [0,1−x_F], with x_E the endpoint sum.",
    "why": "This preserves the tractable weights of the two-terminal zero example without reproducing its one-height factorization. Index four and an iterated staircase triangulation are available before counting, making this cheaper to certify than a general fiber product.",
    "compute": "Sum (1+x_E)^p(1+k−x_F)^q over nonnegative integer tree labels with each triangle sum at most k. Use d=6+p+q, s=d−3 and k≤⌊s/2⌋; the seed check is L(1)=362. Vary inequivalent ordered edge pairs before increasing bundle sizes.",
    "progress_signal": "A negative entry on distinct edges. Record the common-order staircase lifting: over each old simplex the height-one face gives a prism, and the height-zero vertices join its staircase triangulation."
  },
  {
    "idea": "Merge the mod-two gate couplings. First pair one to three marked edges across the two components of 12,34,56,13,124; then test input/output parity pairs on n=1,2,3 repetitions of 12,34,56,13,135.",
    "why": "The disconnected seed is the cheaper experiment: the checks destroy the product explanation for its old zero. Doubling makes every path vertex integral in the restricted lattice, but does not preserve the old γ-vector or triangulation.",
    "compute": "At dilation k transfer weak compositions of 2k, retaining the marked parity bits. For the disconnected word sum A(u,η)B(2k−u,η) over component values and common patterns. For the connected word retain the initial checked bits and compare to the permuted terminal bits. The all-ones flow gives index three; use (d,s)=(11,9) or (5+6n,3+6n), respectively.",
    "progress_signal": "A negative vector after the parity filter, followed by unit determinants in an HNF basis of the checked value-zero lattice. Determinants in the unrestricted flow lattice do not answer this question."
  },
  {
    "idea": "Prioritize simplex-interface gluings with a zero-coefficient control: the six-lane gate word glued to a tripled even cycle, and the four-state binary-character seed glued to a branching triangle tree.",
    "why": "These replace an ordinary product by a sum of products conditional on a complete interface state. Matching vertex labels proves integrality, and matching all-ones centers fixes the index. The gate/cycle instance has the simpler first count.",
    "compute": "Cut 12,34,56,13,124 just before its last gate. For C₂ₘ with tripled edges, sum the cut-flow count F_k(a) times [binom(u+2,2)binom(k−u+2,2)]^{m−1}, u=a₁+a₃+a₅; start at m=2 with s=4m+2. For the code use masks {1,2,4,8,3,5,9,14,15} on F₂⁴ in the integer span of the bit vectors. Match bits (1,2) to none,0,1,2 on root triangle 012. For state counts a,b,c,d, weight the conditional tree count by F(a,b)F(c,d), where F(p,q)=[X^pY^q](1−XY)³/((1−X)⁴(1−Y)⁴). Use s=|V(tree)|+3.",
    "progress_signal": "A negative coefficient after summing the matched states. Certify the matched-pair configuration in its induced lattice; separate quadratic triangulations of the factors are not a certificate for the gluing."
  },
  {
    "idea": "Merge the two closed-gate searches as cyclic transfers with a two-block bottleneck. Use either the odd/even hub partition with one to three blocks (12,34,56,13,G), G=124 or 135, or 123|456 followed by pair partitions from {14|25|36,15|26|34,16|24|35}.",
    "why": "Closing the lanes imposes a return condition absent from the open-network scan. Every simple cycle crosses the bottleneck once or twice, so the total-two slice is integral; the all-ones circulation certifies index three. This ranks later because the transfer state space grows with 2k on six lanes.",
    "compute": "Index transfers by weak six-part compositions of 2k. A partition matrix has entry one exactly when every block total agrees. Take the trace of the product around the cycle, including the closure permutation; inactive lanes are singletons. For connected instances d is the sum over layers of 6 minus the number of blocks, and s=d−2. Start the pair-partition variant with 14|25|36 then 15|26|34 and identity closure.",
    "progress_signal": "A closed word with an exact negative entry and no nonquadratic face or forced-clique obstruction. The open-network results neither exclude it nor supply its required lifting."
  }
]
