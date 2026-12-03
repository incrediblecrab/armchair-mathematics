{
  "action": "team",
  "reason": "Affine C₂ produced 232 cases where the base defect alone missed a positive vertex; affine G₂ was tested only on translation tops. Both merit unrestricted full-flag searches. Affine C₃ adds a rank-four test with two double bonds. The coset reduction allows all three searches to use J = ∅.",
  "hypothesis": {
    "idea": "Test three ways a positive vertex might escape detection: an affine C₂ base or top excluded by the descent restrictions; a nontranslation affine G₂ top; or an affine C₃ top involving all four generators.",
    "why": "For each top w, mark every positive-defect vertex and every vertex with an upward reflection edge to one. The lookup assertion holds for w exactly when the marked set is a Bruhat lower ideal. Thus a failure has a sharp local signature: an unmarked x covered by a marked y. Since x is unmarked, y cannot itself be positive, so y has an upward edge to a positive z.",
    "compute": "In each type, enumerate tops by increasing length and report the last exhausted shell. For each v, obtain all downward reflection neighbors by deleting each letter of one reduced word and evaluating the product, retaining non-cover edges. On [e,w], count both ends of each edge to compute q_w, mark the vertices, then scan covers for an unmarked x below a marked y. For the first hit, give the Coxeter matrix, reduced words for w,x,y,z, and the complete upward-neighbor list at x with exact degrees, verifying d_w(x)=ℓ(w) and d_w(z)>ℓ(w). If there is no hit, distinguish zero-defect bases with positive defect above from bases where the premise was never tested."
  }
}
