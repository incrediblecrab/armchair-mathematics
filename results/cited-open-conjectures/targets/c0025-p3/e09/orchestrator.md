{
  "action": "team",
  "reason": "The Tits equality is not a violation. There is a uniform shortcut for quadratic extension-field stabilizers in GL(2m,2): a simple eigenvalue 1 rules out the linear branch, whose fixed-space dimension is even, and the semilinear branch, whose characteristic polynomial lies in F₂[t²]. This event alone has proportion Σ_{i=0}^{2m−1}(−1)^i/∏_{j=1}^i(2^j−1) ≥ 2/7 for m ≥ 2. That closes the family and suggests a screen for odd extension degrees.",
  "hypothesis": {
    "idea": "Test three unresolved families: prime odd extension-field stabilizers in GL(bm,2), all four maximal parabolics of ²E₆(2), and nonsingular-line actions of PSU_d(2) with 3 dividing d and d ≥ 6.",
    "why": "Each admits an exact test without subgroup character tables. The unitary branch isolates the first infinite sequence where conditioning on determinant one can change the answer.",
    "compute": "For prime odd b, sum rational-canonical class weights where b does not divide the fixed-space dimension and the characteristic polynomial is not in F₂[tᵇ]. These classes miss both branches; use exact fusion if the lower bound is inconclusive. For ²E₆(2), work in the simply connected cover, fuse each rational Levi's semisimple classes, and sum c₂²/c over missed classes with centralizer order c; the center acts trivially on every coset space. For PSU_d(2), track determinant in C₃ while excluding size-one Jordan blocks at each norm-one eigenvalue, then extract the determinant-one coefficient. Compare exact counts using 325D < 89|G|."
  }
}
