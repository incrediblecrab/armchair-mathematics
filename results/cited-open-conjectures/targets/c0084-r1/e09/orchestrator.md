{
  "action": "team",
  "reason": "The E₈ scan showed why losing the sole detector is not enough: the start often becomes positive. A one-step shortening gives an exact filter for keeping the start at zero. Test that mechanism alongside longer affine intervals and a family with more simultaneous maximality constraints.",
  "hypothesis": {
    "idea": "Test three cases in parallel: shorten single-detector tops in B₈ beyond codimension six; extend the full-descent affine A₃ scan to lengths 15–28; and test simply laced stars with four or five leaves, taking J to be all leaves.",
    "why": "For a Bruhat cover w′⋖w and v≤w′, let L(v) count reflections with tv≤w but tv≰w′. Then q_w′(v)=q_w(v)+1−L(v). A zero start stays zero exactly when L(x)=1. A surviving detector of defect δ becomes zero exactly when it loses δ+1 reflections. The affine A₃ scan tests whether its known nonadjacent-lift mechanism can lose its backup detector; the stars test four or five commuting descent constraints at once.",
    "compute": "In B₈ start from the codimension-six single-detector pairs, enumerate lower covers w′ retaining x, and filter on L(x)=1. Recompute the common-descent filter and check every upward neighbor, including formerly zero neighbors. In affine A₃ use J=D_R(w) for each top; in each star enumerate tops u w_J with u minimal and ℓ(u)≤12, modulo leaf permutations. Count degrees using all reflections, not just maximal endpoints. For any failure return reduced words for x,w and a positive witness z, their exact degrees, and the complete list of upward maximal reflection neighbors of x with degrees, including noncovers."
  }
}
