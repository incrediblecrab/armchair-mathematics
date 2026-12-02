{
  "action": "deepen",
  "reason": "A negative coefficient in any gapped minor forces the same coefficient to be negative in a minor with consecutive rows. This makes an exhaustive search possible without enumerating pairs of index lists.",
  "hypothesis": {
    "idea": "Search only minors with rows (0,…,r−1), but test every monomial rather than selected degree layers.",
    "why": "Write λ=(i_{r−1}−r+1,…,i_0), and define μ likewise from J. Applying the moment functional t^n↦P_n independently in r variables to the product of two alternants, then expanding s_λ s_μ by the Littlewood–Richardson rule, gives D(I,J)=Σ_ν c^ν_{λμ} D((0,…,r−1),K(ν)), where K(ν)_m=m+ν_{r−m} for 0≤m<r, padding ν with zeros. The weights are nonnegative integers, and every summand has the original total degree S.",
    "compute": "For r=4,…,8, enumerate partitions ν of length at most r and size at most 24, in increasing size. Compute each representative determinant exactly at b=1, sharing subdeterminants across column lists. Homogeneity recovers the b exponent as S−deg_x−deg_a. Recompute any negative coefficient directly from (8.1) at the reported indices. If none occurs, report the completed bounds: a completed rank rules out every pair I,J with S≤r(r−1)+24, in every layer."
  }
}
