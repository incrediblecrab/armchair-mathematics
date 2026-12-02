{
  "action": "deepen",
  "reason": "Search gain graphs with a coordinate point at every vertex. Unlike the gain-cycle search, this lets short circuits overlap in arbitrary graph patterns. Rank-two flats can have either two or q+2 points, directly targeting variation in lower intervals. One symbolic computation per graph covers every gain order q.",
  "hypothesis": {
    "idea": "For a simple graph J on n vertices and integer q≥1, take the complex vector matroid on all e_i and all e_i−ζ^a e_j for edges ij and 0≤a<q, where ζ is a primitive qth root of unity. Test whether some irregular support graph gives a nonreal gamma root.",
    "why": "The family is closed under contraction up to simplification. A flat is specified by a zero-coordinate set Z and a partition π of the remaining vertices into b connected blocks, with q^(n−|Z|−b) relative phase assignments. Its rank is d=n−b, and its simplified contraction has support (J−Z)/π. Thus the exact computation depends on small graph quotients, not on enumerating q-dependent point sets.",
    "compute": "Memoize F_J=H* by graph isomorphism, with F_empty=1. From QH*=Z compute F_J=(−x)^n−Σ q^(n−|Z|−b)(−1)^d(1+x+⋯+x^d)F_((J−Z)/π), summing over the flat types above except the bottom and discarding quotient loops and duplicate edges. For every connected graph on seven and eight vertices, extract the cubic G symbolically in q. Isolate the real roots of its discriminant to decide whether any negative-discriminant interval contains an integer q≥1; handle degree drops separately. If a failure appears, report the edge list and q, independently rebuild H* from the vector matroid, and give exact coefficients and a Sturm count."
  }
}
