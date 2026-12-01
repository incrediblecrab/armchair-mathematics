[
  {
    "id": "H1",
    "idea": "Look for incompatible maximal-chain contributions, then test matroids that realize the offending chains. This also gives a way to certify an entire rank and ground-set size without enumerating matroids.",
    "why": "For a maximal flag let a_i be the number of elements added at step i. Under a random element order, its minimum labels have the relative order of independent exponential clocks of rates a_i. By Theorem 4.9, G is the sum over flags of the resulting stable-ascent polynomials W_a. Unequal block sizes can favor very different ascent patterns; the question is whether their root gaps still overlap. The existing common-cut evidence favors the conjecture.",
    "compute": "For r=6,7 and r≤n≤15, enumerate positive compositions a of n with a_1=1, as required for simple matroids. Compute W_a exactly: a decreasing run i through j has probability ∏_{k=i}^j a_k/(a_i+⋯+a_k). Multiply over disjoint runs and use inclusion-exclusion to count each exact stable ascent set S⊆[r−2], weighted by t^|S|. Isolate the roots and intersect corresponding gaps across rows. For a nonreal row or two rows with disjoint gaps, compute the full G of each associated nested matroid: take blocks |A_i|=a_i and impose |I∩(A_1∪⋯∪A_j)|≤j for every j.",
    "progress_signal": "Common strict rational cuts certify every simple matroid at that (r,n). A bad row alone is not a counterexample. For an actual matroid, report its exact H* and a Sturm count for G/gcd(G,G′) strictly below its degree on (−∞,0); gamma positivity rules out nonnegative gamma roots."
  },
  {
    "id": "H2",
    "idea": "Test duals of 16-point configurations on a ruled quadric where the line sizes stay fixed but a five-point matching can become coplanar.",
    "why": "Unlike a rank-three line histogram, this rank-four construction distinguishes planes containing two long lines from planes containing five points with no three collinear. The latter are larger than circuit-hyperplanes, so switching one on is not merely the Eulerian correction from relaxing a circuit-hyperplane.",
    "compute": "For p=5,7 put T={0,1,2,3,4}. For each of the 24 five-cycles π on T, take columns (1,i,j,ij) over F_p for cells in T² satisfying i=0, j=0, j=i, or j=π(i). Dualize this rank-four matroid to obtain rank 12. Start by comparing π=(0 1 2 3 4) and (0 1 2 4 3) over F_5: the first matching lies in the plane j=i+1, while the second is not the graph of a fractional linear map. Tabulate the 2^16 subset ranks, obtain dual ranks by complementation, and compute H* from the flats by Propositions 4.6–4.7.",
    "progress_signal": "An exact Sturm deficit for the square-free gamma polynomial, checked against an independent flag computation of H*, gives a witness specified by (p,π). Otherwise, common rational cuts for all distinct polynomials would show that separation survives this change in plane incidence even with identical line histograms."
  },
  {
    "id": "H3",
    "idea": "Make three cliques of different gain densities share a single extra rank dimension, so unbalanced cycles in different cliques compete for the same rank increment.",
    "why": "Glue K_3, K_4 and K_5 at one vertex. Represent edge ij of clique h by all columns e_i−e_j+g u, with g in an additive subgroup of size q_h in a common binary extension field; include the independent coordinate vector u as a column. Before a flag spans u, its extension counts depend on all three densities. After it spans u, none do. Varying the densities independently changes the relative weight of early and late switches.",
    "compute": "Use states (b_1,b_2,b_3,ε), where b_h counts partition blocks in clique h and ε records whether the flat contains u. The rank is Σ_h(|K_h|−b_h)+ε, using clique vertex counts 3,4,5. For c≤b coordinatewise put N=∏_h Stirling2(b_h,c_h). The numbers of coarser flats are N∏_h q_h^(b_h−c_h) for 0→0, N for 0→1 or 1→1, and zero for 1→0. Use these 120 states to count rank-selected flags and compute G by Theorem 4.9. Start with q_h independently in {2,4,16}; the symbolic degrees in the three densities are at most (2,3,4), since the exponents telescope before the switch.",
    "progress_signal": "A failing power-of-two triple specifies an explicit matroid; retain the exact H* and square-free Sturm certificate. If the grid passes, try its rational cuts symbolically: the required signs follow for every q_h≥2 if each signed cut polynomial in the variables q_h−2 has nonnegative coefficients and positive constant term. That would exclude an infinite three-parameter family, not just 27 instances."
  }
]
