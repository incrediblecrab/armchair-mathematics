{
  "faithful": true,
  "refutes_paper": true,
  "known": false,
  "plausible_witness": true,
  "verdict": "genuine",
  "paper_statement": "§8.4, “Larger unimodular defect” (unnumbered question): “Let B be a transversal contained in a facet G, with |B| = k, and let R = G \\ B.” […] “If Y is a set of k − 1 good vertices such that R ∪ Y is a ridge, then R ∪ Y is flat if and only if all maximal minors of the (k − 1) × k matrix with rows π(y), y ∈ Y, lie in {0, ±1}. For k = 2 this is the condition |a| ≤ 1 or |b| ≤ 1 of Proposition 5.4, which we derived from a single determinant; for k ≥ 3 we do not know whether a suitable Y always exists.”",
  "reason": "No minimality is required: §1.3 explicitly says “if S is unimodular, every subset of S is a transversal.” Good vertices avoid B (§3: “the elements of S \\ B good”), and since a ridge has n − 1 vertices (§1.4: “a ridge is spanned by n − 1 vertices of a facet”), all k − 1 members of Y must also avoid R; Definition 4.1 gives exactly the extracted bound, “| det(v, W )| ≤ 1 for every vertex v of Q.” The plane x₁+x₂+x₃=1 contains G but not t=(−1,−1,−1), so the four points form a full-dimensional lattice tetrahedron with facet G and interior centroid 0. The identity triple has determinant 1, and replacing any one column by t gives determinant −1, so every facet is a lattice basis and the entire vertex set is unimodular. With n=k=3 and B=G, the transversal test is vacuous, R is empty, and V\\G={t} cannot supply the two distinct vertices required for Y. The quoted §8.4 passage neither records this obstruction nor cites a source for the question.",
  "check_next": "Distinguish the unnumbered question from “Question 8.5. Is there a smooth Fano polytope Q with ud(Q) ≥ 3?” This tetrahedron has ud(Q)=0; it answers only the suitable-Y question as written."
}
