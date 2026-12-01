{
  "action": "extremes",
  "reason": "Sparse paving offers an attainable extreme, not just a counting bound. For fixed rank r, an explicit modular packing approaches the maximum circuit-hyperplane density as n grows. Deleting blocks realizes every smaller count, so any interval of failing densities can be turned into a finite witness.",
  "hypothesis": {
    "idea": "Test whether tightening h circuit-hyperplanes in U_{r,n} makes H* = H*(U_{r,n}) − h A_r lose real-rootedness, where A_r is the ordinary Eulerian polynomial.",
    "why": "In the W recurrence, one tightened r-set changes the hyperplanes above each of its j-subsets from r−j to one for j≤r−2. Subtracting the Boolean recurrence gives the correction −A_{r−j} on that interval. Corrections add because distinct tightened sets share no (r−1)-subset.",
    "compute": "Start at ranks 5–8, then increase rank. With w_j=(−1)^j(1+x+⋯+x^j), compute the limit L_r of H*(U_{r,n})/binom(n,r−1) by L_1=1 and L_r=−Σ_{j=1}^{r−1} binom(r−1,j)w_j L_{r−j}. Test the entire pencil L_r−λA_r for 0≤λ≤1/r, isolating gamma-discriminant and degree-change values rather than checking only endpoints. Also test the exact finite-n pencil for small n. For an explicit packing, group r-subsets of {0,…,n−1} by their sum modulo n: a largest class has at least binom(n,r)/n blocks and no two share r−1 elements. Take its first h blocks lexicographically at a suspect density. Count a failure only after recomputing the finite polynomial from W and certifying a root deficit by exact square-free Sturm count."
  }
}
