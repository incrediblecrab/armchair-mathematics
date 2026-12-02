[
  {
    "idea": "Test two rank-four boundary vectors with exactly the same product: (0,2,0,0,0) and (1,0,0,1,0), both at k=2.",
    "why": "These vectors are not row reversals, yet both give modulus 12 and the same multiset of theta exponents: 1,1,2,2,3,3,4,4,5,6,7,8. The conjecture therefore predicts identical counts despite different path constraints.",
    "compute": "Enumerate admissible arrays for each vector through weight 24. For a finite path test, include all positive boundary and frequency entries. An entry (c,i) can follow (d,j) on a path exactly when d<c and |i-j|≤c-d; parity is automatic. Compute the maximum weighted chain and reject if it exceeds 2. Independently expand the common RHS: one unrestricted colour for each size not divisible by 12, with a second colour for sizes congruent to 2 modulo 4.",
    "progress_signal": "At the first discrepancy, report the weight, both array counts, and the common product coefficient. This identifies a specific failing vector rather than merely showing that one of the two must fail."
  },
  {
    "idea": "Look for a late discrepancy in the open three-row case n=2, using the asymmetric boundary (1,3,2) through weight 256, or 16 full product periods.",
    "why": "At each odd size, a path can take its two outer-row maxima from opposite neighbouring even sizes. Thus two even columns can each satisfy the level bound separately but be forbidden together. A three-row transfer counts repeated interactions of this kind without enumerating partitions.",
    "compute": "Start with state (u,v)=(1,2) at size 0. From outer-row frequencies (u,v) at size 2t to (s,w) at size 2t+2, set L=6-max(u,s)-max(v,w). Skip L<0; otherwise the transition weight is q^((2t+2)(s+w)) times the sum of q^((2t+1)h) for h=0,...,L. Iterate for t=0,...,127 with integer coefficients through degree 256 and sum the final states. Compare with the stated RHS using modulus 16 and theta exponents 4 and 9.",
    "progress_signal": "A first unequal pair of integer coefficients gives the certificate (n=2, boundary=(1,3,2), weight, LHS, RHS). Agreement through 256 is evidence for this profile, not a proof."
  },
  {
    "idea": "Test whether overlapping path violations break the cancellation predicted for scaled boundaries: take odd L, endpoints k₀=kₙ=(L−1)/2, and all interior labels L−1.",
    "why": "Here the theta exponents and modulus are L times their zero-boundary values. The RHS simplifies to the generating function with every allowed frequency independently capped at L−1. The two sets already differ at L=3: three 2s of colour 1 pass the path test but exceed the cap; two 2s of colour 1 and two 1s of colour 2 obey the cap but fail the path test. Both weigh 6, so a single exceptional array is not a counterexample.",
    "compute": "For (n,L)=(3,3),(4,3),(3,5), enumerate parity-allowed frequency arrays through weight 5L, including the range where two weight-2L exceptions can coexist. At each weight count separately the arrays passing only the path test and those passing only the independent caps. Check the cap generating function directly against the theta factors over one modulus 2nL.",
    "progress_signal": "Unequal counts in the two set differences give the exact signed coefficient discrepancy because arrays passing both tests cancel. Report n, L, weight, and the two counts."
  }
]
