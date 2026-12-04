{
  "action": "deepen",
  "reason": "A₄ is settled by the reported all-powers proof. A₆ remains open. Test defect K=6 in T: in the previously untested three-negative-pool case, all powers except A are bounded, and each row entry is at most affine in A. Thus an exact quadratic test covers that case without an exponent cutoff.",
  "hypothesis": {
    "idea": "Every positive-endpoint 24-row at K=6 on the support (13,35,57,17,37,18) passes. Test all negative-pool profiles, starting with the simultaneous deficits rather than sampling powers.",
    "why": "Write d_j=−T_j for a negative pool and I for the right endpoint’s w-exponent, so I≥2. If T₃,T₅<0, then m+n+B+C=6−d₃−d₅≤4. At that endpoint at least max(0,I−n) of the m factors supply w and cannot supply s. Counting the six s- or t-choices beyond those supplied by the n factors gives F≥max(n,I)+d₃+d₅≥4. If T₄<0 too, write h=α−A=B+F+d₄≥5. Outside the A factors every u-choice uses one of those six choices, so its total u-load j satisfies j≤6. Hence h≤6 and at most one A factor can supply anything other than u.",
    "compute": "For triple deficits enumerate the bounded (m,n,B,C,F) and loads. For each non-A term of (u,v)-load (j,k), its exact A-factor multiplier is binom(A,j−h)binom(j−h,β−k), zero unless 0≤j−h≤1. Form the full determinant M²−LR and decide its sign on nonnegative integer A. For the one- and two-deficit profiles use the grouped determinant with deficits 1–4 and symbolic free pools as at K=5. Report a failure only after independent Ptolemy extraction reproduces the full Laurent triple at the stated center; a pass excludes this layer, not all of A₆."
  }
}
