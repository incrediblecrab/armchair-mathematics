[
  {
    "id": "H1",
    "idea": "Test duals of simple rank-three matroids on 17–24 points with a line of size n−s, for s=3,4,5,6. Search over realizable line systems rather than the pair-budget relaxation.",
    "why": "The evidence favors the conjecture: the closest failures required a fractional second long line. The question is whether several shorter lines that can actually coexist produce the same loss of root separation.",
    "compute": "Cache Δ_k=G_k−G_2 from the dual single-k-line matroid using its two point classes. Start with G_2+Δ_{n−s}. Pack edge-disjoint cliques B on the s outside points. An unmarked B contributes Δ_|B| for |B|≥3; a marked B extends to one point of the long line and contributes Δ_(|B|+1) for |B|≥2. Intersecting marked cliques need different anchors, but at most |B|(s−|B|)≤9 other cliques meet B, so ten anchors suffice; at least eleven are available. Fill uncovered pairs with two-point lines. Start at s=3, then use a DP on at most 15 outside-pair bits to minimize each signed value at rational cuts between roots of the single-long-line polynomial. Sturm-test the distinct histograms wherever separation fails.",
    "progress_signal": "Strict alternating margins, including the endpoints, exclude every matroid in the stated window. A counterexample requires the reconstructed line list, its dual H* independently computed from flags, and a Sturm count over the reals below the degree of the square-free part."
  },
  {
    "id": "H2",
    "idea": "Test rank-six transversal matroids with six slots indexed by the edges of K4. Each of m_i≥3 copies of vertex i can be matched to any slot incident to i; independence means that the chosen copies admit a matching.",
    "why": "Each vertex class spans a rank-three flat, and each pair spans a rank-five hyperplane. Changing one class size therefore changes flags through three overlapping hyperplanes at once. Rank six gives a sharp target: the paper’s nonmatroid example fails the quadratic gamma discriminant by just 7.",
    "compute": "A flat contains 0, 1, 2, or all m_i copies of each type. Filter the 256 possible profiles by testing whether adding an outside copy raises matching rank. In Propositions 4.6–4.7, a lower profile b inside a has multiplicity ∏_i binom(a_i,b_i). Compute G=g0+g1 t+g2 t² and D=g1²−4g0g2, first on sorted quadruples from {3,4,6,12,48,192}, then symbolically using the same profile recursion.",
    "progress_signal": "An integer quadruple with D<0 gives both the exact certificate and the exact polynomial H*=g0(1+x)^5+g1 x(1+x)^3+g2 x²(1+x). Conversely, nonnegative binomial-basis coefficients of D in the gaps m1−3, m2−m1, m3−m2, m4−m3 would exclude the entire infinite family."
  },
  {
    "id": "H3",
    "idea": "Search generic plane rigidity matroids of graphs on seven vertices. Start with two copies of K4 sharing one vertex, adding arbitrary braces between their two disjoint vertex triples.",
    "why": "The two rigid pieces can rotate about their shared vertex. The first brace removes that motion; further braces create circuits crossing the joint. Comparing star-shaped braces with disjoint braces at the same rank tests how circuit overlap changes the flag counts, not just how many dependencies are present.",
    "compute": "Cache ranks for the 2^21 edge subsets of K7 using Laman sparsity: I is independent exactly when every vertex set X of size at least two induces at most 2|X|−3 edges of I. After the brace family, process all 1,044 unlabeled seven-vertex graphs S by increasing edge count. A subset F is a flat of the restriction exactly when cl(F)∩S=F, with closure taken in the rigidity matroid of K7. For proper flats reuse the cached augmented polynomial of F in Propositions 4.6–4.7. Sturm-count the real roots of each square-free gamma polynomial.",
    "progress_signal": "A deficient count yields a graph to report by edge list, with H* independently recomputed by Theorem 4.9 and exact Sturm variations certifying nonreal zeros. Full counts exclude every seven-vertex plane rigidity matroid, whether or not graphs of the same rank share separators."
  }
]
