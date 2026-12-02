{
  "action": "team",
  "reason": "Search three complementary regimes in parallel: signed permutations in types B and D, exceptional type F4, and length-bounded affine rank 3. In each, one choice of J per pair suffices to detect any failure.",
  "hypothesis": {
    "idea": "Look for x of zero defect below a positive-defect vertex such that every positive-defect upward reflection neighbor of x lacks a right descent shared by x and w.",
    "why": "Take J = D_R(x) ∩ D_R(w), where D_R denotes right descents. This J is spherical since it is contained in D_R(w), and x,w belong to M_J. Every other admissible J' is contained in J, so M_J is the smallest eligible neighbor set. Enlarging J to this choice preserves any counterexample.",
    "compute": "For each w, enumerate [e,w] by reduced subwords. Build all reflection edges by deleting each single letter from a reduced word for each upper endpoint, evaluating the resulting word even when it is not reduced. Compute q from graph degrees. For each zero-defect x below a positive vertex, test whether any positive upward neighbor has all descents in J. For a hit, report reduced words for x,w and a positive witness, J, and exact degrees for x, the witness, and every eligible upward neighbor."
  }
}
