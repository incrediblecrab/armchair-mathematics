{
  "action": "synth",
  "reason": "The four-vertex example has two reported frontier edges but no reproducible unrestricted certificate. Angular cuts give a way to test both edges exactly without assuming a dictionary dual remains valid between sites.",
  "hypothesis": {
    "idea": "Both edge bounds can be certified by nonnegative sums of angular hinge fields. For a boundary site h, order the rays from h into P within a supporting half-plane. Set U(x)=R(x−h) above a chosen cut ray and U(x)=0 below it, where R is counterclockwise rotation by 90 degrees.",
    "why": "Pair work vanishes on the same side of the cut. For x above and y below, it is −det(x−h,y−h)≥0. On the active side, U(x)·Λx is exactly the leaf polynomial K_h(x). Thus these fields connect the dictionary roots to inequalities valid for every design.",
    "compute": "Use the reported quadrilateral at ρ=8. For each adjacent pair of reported frontier points, derive its exact support weights w and intercept C. Take hinges based at dictionary sites with cuts through other dictionary sites; fit nonnegative coefficients plus a rigid field so that w₁u²+w₂v²+U·Λx≤C throughout P. On each open arrangement cell the left side is quadratic with Laplacian 2(w₁+w₂)>0, so check the one-sided edge limits, cut edges and vertices exactly, including stationary points on segments. Verify dictionary attainment separately. Failure to fit a hinge certificate is not a counterexample."
  }
}
