{
  "action": "deepen",
  "reason": "The mixed-fiber search put all singleton lifts in a common linear section. That assumption preserves every dependency among the thin directions. Breaking selected dependencies gives a new family with an exact search parameter: the kernel of the lift map on the binary cycle space.",
  "hypothesis": {
    "idea": "Test binary matroids in which two relations among thin directions lift to independent nonzero vectors in the kernel. Start with the seven directions of a Fano plane as the thin set T in Q = F₂⁴, and take any nonempty subset of the eight remaining directions as full fibers.",
    "why": "The Fano thin set has a four-dimensional cycle space C = ker(F₂^T → Q). For singleton offsets b:T → K, a cycle survives precisely when it lies in D = ker(b|C), extending b linearly. Up to a shear and a change of basis in K, D determines the offsets. Thus codimension-two D tests every way to break two independent relations, without enumerating arbitrary lift coordinates. The previous common-section case is D = C.",
    "compute": "Enumerate all D of codimension one or two in C, all full-fiber subsets up to symmetry, and both kernel-retention choices at ranks 9, 11, and 13. For h = codim D, realize C/D in F₂ʰ, extend the quotient map to F₂^T, and split K = K′ ⊕ F₂ʰ. The existing mixed-fiber recurrence then applies over Q ⊕ F₂ʰ: each full direction gives 2ʰ full directions over K′, and each thin direction gives one singleton. If the Fano batch passes, vary T among spanning subsets of F₂⁴ with at least two independent cycles. Screen by exact squarefree Sturm counts; verify any failure from the explicit columns by reduced-kernel inversion and a whole-line Sturm count for H* itself."
  }
}
