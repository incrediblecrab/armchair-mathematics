{
  "action": "team",
  "reason": "The affine A₂ near miss suggests a targeted lift: adding a fourth coordinate can make its unique eligible positive neighbor lose a second required descent. Test that mechanism alongside two independent searches.",
  "hypothesis": {
    "idea": "Test (1) an explicit lift to affine A₃, (2) affine G₂ with either singleton parabolic, and (3) affine D₄ with J consisting of three or all four outer nodes.",
    "why": "For (1), define h(3a+i)=4a+i for i=1,2,3 and L_p(u)=(h(u₁)+4p,h(u₂)+4p,h(u₃)+4p,4−12p). For the logged one-survivor A₂ family, take X=L₀(x), W=L_b(w), b=⌊m/4⌋+1, and J={s₁,s₃}. Both endpoints have both descents. But X₃=8m−5>4>X₁=6−4m, so swapping positions 1 and 3, the old survivor, now loses s₃. This eliminates that neighbor without assuming defects survive the lift. Tests (2) and (3) target mechanisms absent in A₂: unequal root lengths and several simultaneous descent constraints.",
    "compute": "For the lift, start at m=2, check X≤W and q_W(X)=0 first, then vary m and nearby b retaining J. For G₂ and D₄ enumerate tops by increasing length. For every promising pair find an explicit positive z above X and enumerate all upward reflection neighbors in I_W retaining J, including noncovers. Certify any failure with full-interval reflection counts at X, z, and every eligible neighbor; do not restrict degree counts to the embedded subgroup or quotient."
  }
}
