[
  {
    "idea": "Test whether two tree classes lose real-rootedness when mixed at a weight realized by an actual multiplicity word. Append the same suffix β to (3) and (2,1).",
    "why": "The two prefix enumerators are A+3B and A+4B, where A=yz(y²+z²) and B=x²yz. Block insertion is linear, so changing the prefix changes exactly one scalar. This isolates a possible root collision without mistaking an arbitrary polynomial mixture for a tree slice.",
    "compute": "Take β to be k repetitions of any cyclic rotation of (2,7,4), for k=2,…,5. Apply the log's block operators separately to A and B. At i=0, 2, and floor(N/6), extract the two slices and use square-free Sturm counts on their sum with B weighted by λ=5/2, 3, 7/2, 4, 9/2.",
    "progress_signal": "A real-root count below the degree at λ=3 or 4 gives a counterexample: report the corresponding word, i, coefficients, and count with multiplicities. A deficit only at an intermediate weight locates a collision but does not refute the conjecture."
  },
  {
    "idea": "Test degree-10 and degree-12 slices when three block sizes grow at different rates. Use (2n³+1,2n,2n²,2n+1,2n³) and (2n,2n³+1,2n²,2n³,2n+1).",
    "why": "The words have identical multiplicities but put the largest blocks outside versus inside. Unlike proportional growth, moving a contribution from a linear-size block to a cubic-size block can change its order in n. The octic separator tests did not probe this regime.",
    "compute": "For n=2,3,8,16,64,256,65536 and d=10,12, set i=N/2−d. In the determinant recurrence retain only states with the sum of the y and z exponents at most 2d: that sum increases by 2h_x at each insertion. Evaluate binomials using the smaller lower index or its complement, then run square-free Sturm on the full slice.",
    "progress_signal": "Record the multiplicity-weighted real-root count against the actual degree for each word. The state bound is independent of n, so even the largest scale gives exact finite coefficients and a reproducible certificate, not an extrapolation."
  },
  {
    "idea": "Look for a collision of reciprocal root pairs nearest −1 in a bulk slice after a large initial plane-tree block: take (2R,β), with β any permutation of (1,3,5).",
    "why": "This reverses the large-terminal-block regime and tests an interior ee count rather than i=0. Under u=t/(1+t)², pairs nearest −1 correspond to gamma zeros of largest magnitude. Their power sums probe a different failure mode from tests on the first few t-coefficients.",
    "compute": "Use R=40,64,96,128 and i=floor(R/3), floor(2R/3). Initialize from the one-label formula in the log; only initial ee exponents within 9 of the target can contribute through the nine suffix nodes. Form the full slice and its gamma polynomial g. Compute the 5-by-5 Hankel matrix (p[a+b]) for a,b=0,…,4, where p[k] is the kth Newton sum of g's zeros and p[0]=deg(g).",
    "progress_signal": "A negative principal minor certifies nonreal gamma zeros: for real zeros the matrix is a sum of real outer products. Confirm on the original slice by square-free Sturm and publish its coefficients and multiplicity-weighted count. Passing this small matrix test alone is not proof; the evidence so far still favors real-rootedness."
  }
]
