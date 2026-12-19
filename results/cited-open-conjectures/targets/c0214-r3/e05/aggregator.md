[
  {
    "idea": "Test whole arm families with one polynomial per asymmetric core. Start with the rank cut 7≤i+j≤13 in 1≤i≤j≤8, expanding indices 3 and 6 into blocks of lengths (2,3), then (3,2). Also test the 68-cell core (13,12,11,9,8,7,6,5,4,3,2)/(7,3,2).",
    "why": "This has the highest payoff per core: one exact sign test covers two unbounded arm lengths. All three cores exceed the width-7 exclusion. The evidence still favors nonnegativity; a small positive coefficient is not a reason to predict a sign change.",
    "compute": "For a d-cell core with top-right cell x, use its ideal-containment matrix Z and set B[I,J]=Z[I,J] when x∈J but x∉I, zero otherwise. Compute g(s)=(Z^s B Z^(-s-1))[∅,core] for s=0,…,d−1. Form H(u)=Σ_j (−u)^j Δ^j g(0), with Δ the forward difference, and determine its sign on [0,1] by exact real-root isolation.",
    "progress_signal": "H≥0 excludes a negative linear term for every arm on that core. If H(p/q)<0 with 0<p<q, translate by (N,N) and append E east steps then N north steps, taking N=mp and E=m(q−p). Double m until Σ_j [u^j]H·(N+j)!E!/(N+E+j+1)! is negative. Beta concentration guarantees termination; report the finite lengths and exact fraction."
  },
  {
    "idea": "Test the three-cell diagonal cap λ=(w+14,w+11,w+8,w+5,w+2,2,1), μ=(14,11,8,5,2), starting at w=5 and varying w≥4.",
    "why": "This is the cheapest targeted comparison: the sign is determined by two ordinary skew determinants of at most eight rows, regardless of w. The cap is attached to a band containing squares, not to an excluded fence.",
    "compute": "Keep the first five rows and x=(6,7); let B_m add m cells directly below x, and let G_m count its fillings with labels 1,…,t. At x=s the shifted cap contributes s(t+1−s), giving F=(t+2)G_1−2G_2. For ordinary endpoints α/β compute G_m as det[binom(t−1+α_i−β_j,α_i−β_j−i+j)], with negative lower indices giving zero.",
    "progress_signal": "A w with G_2′(0)>G_1′(0) gives the exact certificate 2(G_1′(0)−G_2′(0)). The comparison, not the size of either derivative alone, decides the sign."
  },
  {
    "idea": "Add staggered squares to both sides of a fence. For r=2m, m≥6, keep full ranks i+j=r,r+1 in 1≤i≤j≤r+1. On rank r−1 keep i≡a mod 2; on rank r+2 keep i≡b mod 3 and the diagonal cell. Start with all six residue pairs at m=6.",
    "why": "This tests asymmetric interactions on both boundaries at low cost. The added cells create four-cycles, so the one-leaf fence formula does not apply. The selected cells are a shifted skew shape: the two partial ranks are its lower and upper boundaries.",
    "compute": "For k labels, sum over fillings of the two central ranks. Each retained lower cell contributes the minimum of its upper-neighbor labels; each retained upper cell contributes k+1 minus the maximum of its lower-neighbor labels. A transfer along the central fence needs only the last two labels. For d retained cells, compute L=Σ_{k=1}^d (−1)^(k−1) binom(d,k)F(k)/k.",
    "progress_signal": "L<0 certifies the explicit triple (m,a,b). Multiplying by lcm(1,…,d) makes the entire sign test integral."
  },
  {
    "idea": "Notch a rank cut independently at both ends. In 1≤i≤j≤16, keep cells above some point of A={(1,11),(4,8),(6,6)} and below some point of B={(8,16),(10,14),(12,12)} in coordinatewise order. Then vary A and B on their respective ranks.",
    "why": "The seed breaks the symmetry of the logged rank cuts while retaining a computational advantage: all maximal chains have 13 cells, so only 34 positive-argument counts are needed for its 80-cell polynomial.",
    "compute": "For the seed (16,15,14,13,12,11,10,9,6,5,2,1)/(10,9,8,4,3), reciprocity gives F(t)=F(−12−t) and roots 0,−1,…,−12. With D(t)=t(t+1)⋯(t+12), write F(t)=D(t)(t+6)R((t+6)^2), deg R=33. Compute F(s) by ideal-containment transfer for s=1,…,34 and interpolate R exactly.",
    "progress_signal": "The seed certificate is 6·12!·R(36)<0. For another notch pattern, recompute the cell count and reciprocity parity rather than reusing the seed's degree."
  },
  {
    "idea": "Remove one side of the first fork: test λ/(3), first for λ=(11,9,7,5,3,1), then for λ=(n−1,n−3,…) with n≥12 and for asymmetric λ=(a,b,c,6,4,1) with 8≤c<b<a≤18.",
    "why": "The logged μ=(2) search stops just before the two minima appear. The first seed is small, and a single auxiliary derivative has an exact threshold against which to test it.",
    "compute": "Let G count the straight shape, Q count λ/(2,1), and ∇G(t)=G(t)−G(t−1). Splitting fillings according to which minimum receives 1 gives F_{(3),λ}(t)=∇³G(t)−Q(t−1). If C_k counts k strict inclusions from (2,1) to λ, then Q′(−1)=Σ_k (−1)^(k−1)H_k C_k, where H_k=Σ_{j=1}^k 1/j.",
    "progress_signal": "For the first seed, the straight-shape product gives (∇³G)′(0)=1/2772. A harmonic sum strictly above 1/2772 certifies that seed; the threshold minus the sum is its coefficient. For asymmetric λ, compute (∇³G)′(0) afresh."
  },
  {
    "idea": "Join a rectangle to the capped band along q=2 or 3 columns. Start with (m,a,w,q)=(3,2,5,2), giving (15,14,10,8,6,4,3,2,1)/(10,9,7,5,3).",
    "why": "Neither the unadorned capped-band search nor the single-cell arm certificate tests the joint values at this seam. Comparing a×w and w×a rectangles varies their boundary distribution without changing their standalone polynomial.",
    "compute": "Translate (2m+4,2m+2,…,6,4,3,2,1)/(2m+1,2m−1,…,3) by (a,a). Put the rectangle in rows 1,…,a starting at column a+2m+5−q, with w≥q. For k labels tabulate band counts B_k(y) by the q overlap values and rectangle counts R_k(y) with the corresponding bottom values componentwise ≤y. Interpolate F(k)=Σ_y B_k(y)R_k(y) at k=0,…,3m+10+aw.",
    "progress_signal": "The seed has F(2)=5804 as a seam-indexing check. Only explicit parameters with F′(0)<0 and its exact rational value certify failure."
  },
  {
    "idea": "Peel opposite extrema from P={1≤i≤j≤b : j≥h+1, i≤b−p}, with unequal h,p≥2 and b−h−p≥3. Start at (b,h,p)=(13,3,5); deleting both gives (13,12,11,10,9,8,7,5)/(4,2,1).",
    "why": "One strict-chain histogram tests three shapes: P, a one-end deletion, and the two-end deletion. This probes asymmetric diagonal contacts without three separate interpolations.",
    "compute": "Count strict chains C_k from (h,…,1) to (b,b−1,…,p+1), giving G(t)=Σ_k C_k binom(t,k). Removing a unique extremum takes a backward difference, so the three polynomials are G, ∇G and ∇²G. In particular, the two-end linear coefficient is Σ_{k≥3}(−1)^(k−1)(k−1)(H_{k−1}−1)C_k.",
    "progress_signal": "For the two-end seed, (∇²G)(2)=7005 is an independent ideal-count check. A negative derivative at zero must be reported with the corresponding deletion, not merely the parent P."
  },
  {
    "idea": "Attach a one- or two-cell bottom row to an ordinary skew band. For two cells start with λ=(w+8,w+6,w+4,w+2,w,2), μ=(8,5,2,1), w=5. For one cell use h=5,…,7 rows [c_i,c_i+w−1], w∈{4,5}, c_h=h, with both drops 1 and w−2 occurring, and append (h+1,h+1).",
    "why": "One exact calculation handles both proposals. The one-cell case varies the overlaps inside the band; the two-cell case adds an order constraint between the attachment values. Enumerating nested ideals costs more than the three-cell cap's determinant shortcut.",
    "compute": "Let A be the band, r the new row length, and p_j the cell above its jth entry. Enumerate ∅=I_0⊆I_1⊆⋯⊆I_r⊆I_{r+1}=A with p_j∈I_j. For each piece I_i minus I_{i−1}, count surjective fillings on k_i levels by strict ideal chains, allowing zero levels only for the empty piece. Put K=Σ_i k_i. Summing over the ordered bottom labels gives binom(t+r,K+r) times the product of those counts.",
    "progress_signal": "Weight each product by (−1)^(K−1)r!(K−1)!/(K+r)! and sum. This is the linear coefficient itself; a negative total and the specified band and row certify the shape."
  },
  {
    "idea": "Test two successive two-cell seams. Start with the 38-cell rectangle–rectangle–staircase seed (15,14,11,10,9,5,4,3,2,1)/(11,10,6,5,4). Then try the width-two bent strip on the 68-cell core, starting at (E,N)=(4,3).",
    "why": "These constructions test whether the two seams interact through the middle rectangle. They rank last on cost: unlike a single arm or seam, they need a joint distribution at two separate interfaces.",
    "compute": "For the first family, stack a b×v rectangle above an a×w rectangle above a c-row shifted staircase, aligning the upper block's leftmost two columns with the lower block's rightmost two at each seam; the seed has (c,a,w,b,v)=(5,3,5,2,4). For the strip, translate the 68-cell core by (N+2,N+2), put C=N+15 and R=C+E, and prepend N rows [R−1,R] followed by two rows [C−1,R]. For each label count, tabulate the middle block jointly by its two seam pairs and sum compatible outer-block counts using componentwise inequalities.",
    "progress_signal": "Interpolate the resulting filling counts at 0,…,d, where d is the total cell count. Require a negative derivative for the full glued shape, not a negative term from expanding an individual seam."
  }
]
