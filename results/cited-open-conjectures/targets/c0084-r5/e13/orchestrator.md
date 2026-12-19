{
  "action": "deepen",
  "reason": "The evidence favors the assertion. The finite nonsimply-laced exchange has a specific replacement to test: in a B₂ plane, the only possible intrinsic length pairs for a lost descent are (1,2) and (2,3).",
  "hypothesis": {
    "idea": "Replace the positive neighbor y by the other vertex y′ of the same intrinsic length in the dihedral plane coset. Test whether its reflection root has smaller height and d_w(y′) ≥ d_w(y) at a neutral base.",
    "why": "The replacement has right descent j and lies below ys_j ≤ w. It is an actual upward reflection neighbor of x: it is above x by dihedral order, and opposite parity makes y′x⁻¹ a reflection in the plane. A degree inequality would therefore preserve positive defect; strict height descent would guarantee termination even if another descent is lost.",
    "compute": "Enumerate right-j-stable lower ideals I in B₃ and B₂×A₁, testing both root-length orientations and both A₂ and B₂ planes where present. Retain exchanges for which every maximal element of I above the base u has length d_I(u). Check that λ−μ is a nonzero nonnegative combination of positive plane roots for the old and new labels, and compare degrees at y and y′ counting only labels outside the plane. Nonnegative differences in every slice sum to the required inequality, since the plane contributions agree. If a difference is negative, use that slice to target principal intervals; report a counterexample only after certifying a neutral base, a positive witness, and every eligible upward product."
  }
}
