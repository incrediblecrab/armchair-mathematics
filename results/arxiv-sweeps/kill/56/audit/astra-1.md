{
  "faithful": true,
  "refutes_paper": true,
  "known": false,
  "plausible_witness": true,
  "verdict": "genuine",
  "paper_statement": "§8.4, “Larger unimodular defect” (unnumbered question after Question 8.5): “Let B be a transversal contained in a facet G, with |B| = k, and let R = G \\ B.” … “If Y is a set of k − 1 good vertices such that R ∪ Y is a ridge, then R ∪ Y is flat if and only if all maximal minors of the (k − 1) × k matrix with rows π(y), y ∈ Y, lie in {0, ±1}.” … “for k ≥ 3 we do not know whether a suitable Y always exists.”",
  "reason": "Minimality is not required: §1.3 explicitly says “if S is unimodular, every subset of S is a transversal.” Section 3 calls “the elements of S \\ B good”, so Y avoids B; it must also avoid R because |R| + |Y| = n − 1 and §1.4 says “a ridge is spanned by n − 1 vertices of a facet, and we identify it with this set of vertices.” Definition 4.1 gives exactly the extracted bound: “A ridge W of Q is flat if | det(v, W )| ≤ 1 for every vertex v of Q.” The three coordinate vectors span the facet plane x₁+x₂+x₃=1, the fourth vertex has coordinate sum −3, and the four have barycentre 0, strictly inside the tetrahedron. Every facet triple has absolute determinant 1: the identity has determinant 1, and replacing any one column by (−1,−1,−1) gives −1, so Q is smooth Fano and its entire vertex set is unimodular. Thus B=G is a transversal with n=k=3 and R=∅, but only one good vertex is available for the required two; the supplied paper does not record this obstruction.",
  "check_next": "No further computation is needed for the unnumbered question. Keep it separate from Question 8.5, “Is there a smooth Fano polytope Q with ud(Q) ≥ 3?”: this witness has ud(Q)=0."
}
