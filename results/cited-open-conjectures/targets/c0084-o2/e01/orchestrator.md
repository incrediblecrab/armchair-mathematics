{
  "action": "team",
  "reason": "It suffices to search with empty J. For maximal w, [e,w] is a union of right W_J-cosets, and right multiplication by W_J preserves the undirected left-reflection graph on it. Thus defect is constant on each coset. Every upward reflection neighbor of maximal x lies outside its coset and has the same defect as its coset maximum. Consequently any corrected parabolic counterexample is already a full-flag counterexample with the same x,w,z.",
  "hypothesis": {
    "idea": "Test three regimes in parallel: finite F₄ as an exhaustive control; affine C̃₂ and G̃₂; and crystallographic hyperbolic rank-three diagrams with Coxeter triples (2,4,6) and (2,6,6). First check the scope of any full-flag theorem in the citing paper so the search does not duplicate proved cases.",
    "why": "The decisive configuration is a zero-defect x below a positive-defect z but with no positive-defect upward reflection neighbor. The finite control checks that the previously rejected F₄ witness is correctly discarded; the infinite families test whether the configuration first appears in longer intervals.",
    "compute": "Enumerate w by increasing length. Build [e,w] by subwords. At each vertex v, delete each letter of one reduced word for v and evaluate the resulting element even if the word is no longer reduced: these are exactly its downward reflection neighbors. Reverse these edges to obtain all upward neighbors, not just covers. Compute q from degrees and propagate the existence of positive defect downward along covers. For the first hit, return the Coxeter matrix, reduced words for x,w,z, a Bruhat subword certificate for x≤z≤w, and the complete upward-neighbor list at x with exact degrees. If none occurs, report the exhaustive length bound per type."
  }
}
