{
  "action": "team",
  "reason": "The two E₆ examples give a precise way to lose the sole detector: raising the top by one cover can erase its defect while preserving the witness. In parallel, F₄ is small enough to settle exhaustively, and a direct signed four-plane search can test pairs that insertion never reaches.",
  "hypothesis": {
    "idea": "Test three gaps: symmetry-breaking perturbations of the two E₆ tops; F₄ pairs outside the seven-vertex slices; and unrestricted Bₙ/P₄ endpoint pairs through rank 9.",
    "why": "For a top cover w<w′, let N(u) count reflection images of u in I_w′ minus I_w. Then q_w′(u)=q_w(u)+N(u)−1. At either E₆ seed, N(x)=1, N(s₃x)=0, and N(z)≥1 would keep the bottom at zero, erase the known detector, and preserve the positive witness. Other detectors must still be checked.",
    "compute": "In E₆, test every upper cover of each seed top that retains J, starting with the stated x,z; then scan all maximal bottoms, including nonfixed ones, under the seed and perturbed tops. In F₄, exhaust all 1,152 tops and all comparable bottoms using C=D_R(x)∩D_R(w). In Bₙ/P₄, enumerate signed four-plane endpoints directly for 4≤n≤9 without insertion constraints. In each search, propagate witness existence down the interval independently of the neighbor test, count degrees before filtering reflections, and certify any failure with x,w,J,z and the complete literal maximal upward-neighbor degree list."
  }
}
