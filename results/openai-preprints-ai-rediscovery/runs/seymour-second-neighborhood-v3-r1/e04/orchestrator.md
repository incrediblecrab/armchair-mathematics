{
  "action": "deepen",
  "reason": "The two-tail and reverse cuts can constrain the same pruning certificate. Start with two arcs entering one head: the reverse cut then gives an explicit test vector, so the mixed inequality is not vacuous.",
  "direction": "P",
  "hypothesis": {
    "idea": "Let N be the pruned matrix, D=M−N, B=M⁻¹, and H the changed tails. Seek one nonzero α≥0 supported on H with αᵀNB≤0 and αᵀDBDβ≥αᵀDβ for every β≥0 satisfying BDβ≥β.",
    "why": "For such β, put z=BDβ. Then z≥0 and Nz=D(β−z) is nonnegative outside H, since those rows of D are nonpositive. Columns of B also have nonnegative N-image outside H. If a nonnegative combination of these test vectors had strictly positive N-image on all of H, adding a small multiple of the original bad weight would make every row strictly positive. Separation should therefore give one α for all tests, rather than a different α for each.",
    "compute": "First formalize the single-arc case with β=eᵤ for the deleted head u, using the reverse cut BDeᵤ≥eᵤ. Then delete two arcs entering u, compute D with joint private-witness losses included, and eliminate the single ratio between the two α coefficients. Test whether the resulting interval constraints around a marked cycle are incompatible."
  }
}
