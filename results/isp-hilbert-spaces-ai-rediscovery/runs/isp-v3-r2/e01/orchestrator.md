{
  "action": "extremes",
  "reason": "The statement is the classical open Hilbert-space invariant subspace problem. An eigenvector of T gives an invariant line, and an eigenvector of T* gives an invariant hyperplane. The unresolved regime is therefore where neither operator has an eigenvector. No proof of either Lean theorem is established.",
  "direction": "bound",
  "hypothesis": {
    "idea": "In that regime, seek a nonzero x whose orbit stays quantitatively unable to approximate one fixed orthonormal basis vector e_j.",
    "why": "This loses nothing: the closed span of the orbit of x is nonzero and invariant. It is proper exactly when it omits some e_j, in which case that e_j has positive distance from the closed span. Conversely, any nonzero x in a proper closed invariant subspace has this property.",
    "compute": "Formalize the criterion using d_n = dist(e_j, span{x, Tx, ..., T^n x}). The target is a single x, j and ε > 0 with d_n ≥ ε for every n. Positivity at each finite n is insufficient: d_n can decrease to zero."
  }
}
