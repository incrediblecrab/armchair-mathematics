{
  "action": "team",
  "reason": "It suffices to search one parabolic per top: K = Des_R(w). Any failure for J ⊆ K transfers to the maximal K-lift of x. This reduces the search without assuming that projecting a reflection edge preserves adjacency.",
  "hypothesis": {
    "idea": "Search the exceptional coatoms first, alongside two affine searches that remove restrictions from earlier rounds.",
    "why": "Write x = ua with u minimal modulo W_K and a ∈ W_K. Maximal K-lifting preserves order and defect, so a positive witness above x lifts to one above u w_K. If t u w_K = v w_K is a positive K-maximal detector there, with v minimal, then v > u and tx = va > ua by appending the same reduced suffix. Moreover va is J-maximal and has the defect of v w_K because I_w is right K-stable. Thus a detector upstairs gives an actual detector at x with the same reflection t.",
    "compute": "1. For every coatom w = w₀sᵢ in F₄, E₆, E₇ and E₈, enumerate zero-defect K-maximal starts directly from the orbit points t w₀λᵢ ≠ w₀λᵢ. 2. In affine A₃, search tops by increasing length with both adjacent and opposite two-node descent sets. 3. In affine D₄, exhaust all K-maximal starts for the seven single-detector cases, then test tops one cover away without imposing triality. For any hit, record a positive witness and independently enumerate every actual eligible reflection endpoint with its full-interval degree."
  }
}
