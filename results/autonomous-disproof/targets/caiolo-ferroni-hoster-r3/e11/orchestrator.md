{
  "action": "deepen",
  "reason": "The last two exhaustive fiber searches found common separators. Change the mechanism: test whether truncating two asymmetric branches separately, then truncating their sum, can force a root collision.",
  "hypothesis": {
    "idea": "Set A=Tr_5(U(3,a)⊕U(3,b)), B=Tr_6(U(3,c)⊕U(4,d)), and M=Tr_r(A⊕B) for 7≤r≤10. Independently choose the four excess sizes (a−3,b−3,c−3,d−4) from {0,1,t,t²}, with integer t≥2.",
    "why": "The two inner rank caps suppress different flags before the outer cap is imposed. Placing the fastest-growing blocks in the same branch versus opposite branches tests an interaction absent from a single truncated sum.",
    "compute": "Compute flag counts exactly: in a direct sum, split each requested rank into two weakly increasing component rank sequences; truncation preserves all flags strictly below the new top. Form G(t,z). For each family, isolate the real zeros in t of its leading coefficient, constant coefficient and discriminant in z. Sturm-test one integer per integer-containing open cell and every exceptional integer separately; if the discriminant vanishes identically, factor over Q(t) first and track exceptional specializations. This tests all integer scales, not just a grid. Recompute any failure by incidence convolution and certify the square-free root deficit for H*."
  }
}
