{
  "action": "team",
  "reason": "Slicing retains the joint coverage information lost by the individual fiber-mass bound. It gives a route to the sharp half bound for arbitrarily many coplanar axes and isolates what a transverse cylinder must cover.",
  "direction": "P",
  "hypothesis": {
    "idea": "Slice parallel to a plane containing two or more axes. Cylinders with axes in that plane become plank covers on each slice; transverse cylinders must cover the actual gaps between those planks.",
    "why": "For coplanar axes, let w_v(t) be the width in direction v of the section at height t, with heights normalized to [0,1]. Each w_v is nonnegative and concave, so w_v(1/2) ≥ ∫w_v and w_v(t) ≥ 2 min(t,1−t) w_v(1/2). Taking the minimum over v before integrating gives ∫min_v w_v ≥ (1/2) min_v ∫w_v. The planar plank theorem bounds the slice cost by the left side after integration; the integrals on the right are shadow areas after restoring the height factor.",
    "compute": "1. Prove the coplanar result, passing from measurable slice bases to open interval covers before applying the finite plank theorem. 2. Seek a quantitative planar plank inequality with an uncovered set: bound its area from below in terms of the width deficit and section geometry, then charge that area to transverse cylinders by coarea. 3. Test that charge exactly on the rectangular slices of K_n with two edge axes and one arbitrary transverse axis: the gap is a Cartesian product of the two residual coordinate sets, and a single transverse base must contain the union of their projections, not just the largest projected slice."
  }
}
