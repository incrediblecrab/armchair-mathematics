[
  {
    "id": "H1",
    "idea": "Test planar rigidity matroids in which a conic dependency and two collinear-triangle dependencies can be switched on separately or together.",
    "why": "The existing evidence favors the conjecture. This test targets an interaction absent from the log: six points on a conic make the nine bars of K3,3 dependent, while two secants through a seventh point create three-bar circuits. Each circuit shares a bar with the K3,3, so changing a low-rank flat can also change the flags through the larger dependency.",
    "compute": "Over F_101 put p_i=(i,i²) for i=0,...,4, p_5=(5,25+u), and p_6=(2+v+w,6+3v+5w), with u in {0,1} and v,w in {0,3}. Take K3,3 on {0,1,2}|{3,4,5}, join 6 to 0,3,1,4, and add any two of the six within-side edges. Each bar ij is a column with p_i-p_j in vertex block i, its negative in block j, and zeros elsewhere. There are 120 matrices with 15 columns each. Enumerate subset ranks and flats, then compute the gamma polynomial g by Theorem 4.9.",
    "progress_signal": "Count negative roots of the square-free part of g by Sturm. A count below its degree certifies non-real roots because gamma positivity and g(0)>0 exclude nonnegative roots. Retain the coordinates, braces, expanded H* and exact Sturm variations. If all pass, use rational root isolation to decide whether switching on all three dependencies destroys a common separator for any fixed brace pair."
  },
  {
    "id": "H2",
    "idea": "Superpose two Vámos block-rank functions on overlapping four-block sets, rather than stretching one Vámos matroid.",
    "why": "The two rank constraints can remain independently nonrepresentable after superposition. If both exceptional pairs are {3,4}, the Ingleton left-minus-right slacks on the ordered block tuples (1,2,3,4) and (5,2,3,4) are respectively -a and -b. Their shared three blocks let both constraints affect the same flags.",
    "compute": "On four blocks let V have ranks 0 on the empty set, 2 on singletons, 3 on pairs except one exceptional pair of rank 4, and 4 on larger sets. Set f=aV_1234+bV_2345, restricting each summand to its support. Fix the first exception at {3,4}; try all six second exceptions and (a,b)=(1,1),(2,1),(1,2). Give block i exactly f({i}) clones. The natural matroid rank on a count vector x is R(x)=min over S⊆[5] of f(S)+sum_{i∉S} x_i. A vector represents flats exactly when every available one-clone addition raises rank. There are at most 5,145 vectors per case; compute H* by Propositions 4.6–4.7, weighting subvector y≤x by the product of binom(x_i,y_i).",
    "progress_signal": "A square-free Sturm deficit for g, accompanied by the two exceptional pairs, weights and exact H*, is a counterexample. Otherwise, seek common rational cuts across all six placements at each weight pair: that would certify separation even as the relative positions of the two rank defects change."
  },
  {
    "id": "H3",
    "idea": "Search an unbounded family of ordered matroid free products: P=PG(a-1,q) on the left and N=M(K4) direct-sum U(2,q^m) on the right.",
    "why": "The free-product rank is min(r_P(X)+|Y|, a+r_N(Y)). Thus missing projective rank can absorb dependencies on the right, but only up to a threshold. Changing m changes the relative abundance of flags on either side of that threshold; this is neither a retained-point connection nor a mixture of two endpoint polynomials.",
    "compute": "Use a=4,5,6 and m=1,2,4, with prime powers q≥11. The flats are precisely (X,Y) with X a proper P-flat and |Y|-r_N(Y)<a-r_P(X), together with (E(P),Y) for Y an N-flat. Store only dim(X) as vector-space rank, the six-bit K4 edge mask, and the number k of selected line points. For proper X, k≤a+1. Gaussian binomials count projective subflats and ordinary binomials count line subsets. Use these multiplicities in Propositions 4.6–4.7 to compute g(q,z) exactly. Test q=11,101 first, then compute square-free Sturm variations in z over Q(q), taking coefficient signs at q→+∞.",
    "progress_signal": "An eventual Sturm deficit identifies a parameter ray: specialize to increasing powers of 11 until the deficit is certified, and report that q, the exact H*, and the specialized Sturm sequence. Conversely, a full count with an explicit bound beyond the last sign change excludes an infinite tail of the family, not just the sampled fields."
  }
]
