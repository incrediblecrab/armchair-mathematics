{
  "action": "deepen",
  "reason": "Test gluing along a line rather than a point. This introduces flats whose span meets the gluing line but whose trace on the shared matroid is empty. Their multiplicity can be varied without changing the rank.",
  "hypothesis": {
    "idea": "Take A=PG(a−1,q). In PG(b−1,Q), retain every point off a line W and exactly q+1 points on W, obtaining B, where q≤Q are prime powers. Form the generalized parallel connection of A and B by identifying a full line of A with the retained points of W. The common restriction is U_{2,q+1} and is modular in A, so the construction gives a matroid of rank a+b−2.",
    "why": "For Q>q, a flat of B can span a subspace meeting W in one of Q−q deleted points. Such a flat has empty shared trace but different superflat counts from one whose span misses W. Large Q at fixed q tests whether this distinction destroys real-rootedness.",
    "compute": "Start with a+b−2=7 or 9 and a,b≥3, testing both assignments of the component ranks. Enumerate flat pairs with equal shared trace T; their rank is rk(F_A)+rk(F_B)−rk(T). Count extensions on each side by Gaussian subspace counts, matching the actual trace before aggregating and keeping deleted directions distinct from a zero intersection. Compute Γ by KH*=B and use exact Sturm counts as Q grows. Verify any failure by Möbius convolution on the explicit flat lattice."
  }
}
