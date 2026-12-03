{
  "action": "extremes",
  "reason": "Study the active pairs of an optimal Euclidean chart. Unlike a scalar coloring, this tests all target coordinates simultaneously and gives an exact identity relating distortion to the source geometry.",
  "direction": "P",
  "hypothesis": {
    "idea": "For a finite b-doubling source, minimize t subject to dᵢⱼ² ≤ ‖yᵢ−yⱼ‖² ≤ t dᵢⱼ² in dimension k. Test whether, for k ≥ k(b) and t > T(b), the tight edges admit a perturbation in the existing k coordinates that decreases t.",
    "why": "Let u and l be nonnegative multipliers on tight upper and lower edges, normalized by ∑uᵢⱼdᵢⱼ² = 1. Stationarity gives ΩY = 0 for the signed graph Laplacian Ω = Lᵤ−Lₗ. Pairing with Y gives ∑lᵢⱼdᵢⱼ² = t, so the source Gram matrix G satisfies tr(ΩG) = 1−t. Every equilibrium stress therefore detects a descent direction in the ambient Hilbert space. The missing step is to realize descent in the target without adding coordinates.",
    "compute": "Derive the multiplier identity and the second-order feasibility test for Y+hV+h²W. Search first for V supported on a source net ball that preserves tight lengths to first order, with W correcting the second-order errors. Test against the entire polytope of equilibrium stresses: a negative eigenvector for just one stress does not certify descent. Check folded line grids as controls for locally jammed but globally suboptimal charts."
  }
}
