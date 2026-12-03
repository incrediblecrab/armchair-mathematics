[
  {
    "idea": "Test the Held simple group He on the 2,058 cosets of Sp₄(4):2.",
    "why": "The stabilizer contains Sylow 5- and 17-subgroups; 7 is the only prime dividing |He| but not the stabilizer order. The second paper counts missed classes, but their sizes, not their number, decide this case.",
    "compute": "Use the ATLAS degree-2,058 permutation representation. For one representative x of each He-class C, compute f(C) = 2058 − NrMovedPoints(x). Sum D = Σ|C| over the classes with f(C) = 0. This needs neither subgroup fusion nor enumeration of the 4,030,387,200 group elements.",
    "progress_signal": "First sum the sizes of classes whose orders are divisible by 7; this is a certified lower bound. If it does not exclude the action, retain the complete zero-fixed-point class list, check Σ|C|f(C) = |He|, and compare 325D with 89|He|."
  },
  {
    "idea": "Test PSUₙ(2) on nondegenerate Hermitian 2-spaces for 5 ≤ n ≤ 12, starting with n = 6 and 9.",
    "why": "A unitary element can preserve a nondegenerate plane without preserving a nonsingular line: its restriction can be a single size-two Jordan block. The nonsingular-line exclusions therefore do not transfer. At multiples of three, the determinant-one condition also matters.",
    "compute": "Enumerate conjugacy types of the full unitary isometry group Uₙ(2) by eigenvalue orbits under a ↦ a⁻² and their Jordan partitions. There is no orbit of length two: a⁴ = a implies a³ = 1 for a nonzero eigenvalue. Thus a nondegenerate plane exists exactly when the three norm-one eigenvalue partitions collectively contain a part 2 or at least two parts 1, by orthogonal decomposition into unitary blocks. Keep determinant-one types and sum their Uₙ(2)-class sizes when neither condition holds. Divide by |SUₙ(2)|; its center acts trivially on planes.",
    "progress_signal": "At n = 6 the order-11 elements have shape 5+1 and must contribute 2/11 to δ. The remaining derangement mass must be strictly below 329/3575 for this parameter to violate the bound. Retain the missed partition types and their exact weights."
  },
  {
    "idea": "Test split E₇(2) on the maximal parabolic cosets E₇(2)/P₇, using the 56 minuscule weights rather than enumerating cosets.",
    "why": "At q = 2, a torus element can have a centralizer larger than the torus. Frobenius can then stabilize a whole centralizer orbit of weights without fixing any individual weight. Counting only fixed weights can therefore overestimate δ.",
    "compute": "For each Weyl class representative w, enumerate the finite torus T_w = ker(2w−I) on the rational coroot torus. For each t in T_w, form W_t from reflections in roots trivial on t. Mark t missed exactly when w stabilizes no W_t-orbit on the 56 weights W/W(E₆). These orbits index the components of the t-fixed parabolic variety; a stable component has a rational point, and its centralizer parabolic contains a Sylow 2-subgroup, so the test covers every unipotent part. If m_w torus elements are missed, the exact proportion is Σ_w m_w/(|T_w|·|C_W(w)|).",
    "progress_signal": "The six order-129 classes identified in the second paper must contribute at least 6/129: their centralizers have order 129, whereas 43 does not divide |P₇|. A certificate is the short table of (|C_W(w)|, |T_w|, m_w) and its exact rational sum compared with 89/325."
  }
]
