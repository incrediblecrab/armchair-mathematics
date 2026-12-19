[
  {
    "idea": "Test two rank-four boundaries with identical products but no row-reversal symmetry: A=(k-3,3,0,0,0) and B=(k-2,1,0,0,1), for k=3,4,5.",
    "why": "The supplied Yao preprint claims a proof of exactly this identity as (1.8), so the evidence favors equality. This pair gives an independent test: for both boundaries the twelve theta exponents, before reduction modulo 2k+8, are 1,1,2,2,3,4,4,5,6,7,8,9. The product cannot distinguish concentrating three boundary units at one interior vertex from distributing them as in B.",
    "compute": "Enumerate parity-allowed frequency arrays through size 20 for each boundary. Include the fixed boundary entries and compute the heaviest chain of occupied cells: a cell at row c, label i can precede one at row d, label j exactly when c<d and |i-j|<=d-c. Every such chain extends to a full path. Count each array once if its maximum is at most k, and expand the shared product through the same degree.",
    "progress_signal": "Unequal counts at degree N guarantee that at least one boundary fails. Report the specific boundary, N, its exact count and the shared product coefficient. Compare even when the two counts tie, since both could miss the product."
  },
  {
    "idea": "Search deeply at n=2 with boundary (a,1,a), a=1,2,3, where a theta residue coincides with its own complement.",
    "why": "The modulus is M=4a+6 and the theta exponents are 2 and M/2. The latter contributes two numerator factors at every degree congruent to M/2 modulo M, although there is only one odd-part colour. Three rows make it cheap to test this cancellation over many periods.",
    "compute": "Set u_t=f_(2t)^(1), v_t=f_(2t)^(3), w_t=f_(2t+1)^(2), starting with (u_0,v_0)=(a,a). Transfer from (u_t,v_t) to (u_(t+1),v_(t+1)) by summing over nonnegative w_t satisfying w_t+max(u_t,u_(t+1))+max(v_t,v_(t+1))<=2a+1. This tests all paths through the middle cell exactly. Weight each transition by q^((2t+1)w_t+(2t+2)(u_(t+1)+v_(t+1))). Set frequencies above size 12M to zero and compare integer coefficients through 12M.",
    "progress_signal": "Record the first differing degree and both coefficients. Agreement through 12M rules out a discrepancy over twelve full periods for that boundary, not at higher degrees."
  },
  {
    "idea": "Test whether opposite counting errors cancel when the product simplifies to independent multiplicity caps. Take n=3,4 and boundary (s,2s,...,2s,s), with s=1,2.",
    "why": "Here the theta exponents and modulus are those at k=0 multiplied by 2s+1. Counting numerator residues over one period reduces the RHS to a cap of 2s copies per allowed coloured part. The two models already disagree on individual arrays of size 4s+2: 2s+1 copies of (size 2, colour 1) are path-admissible but exceed the cap. Conversely, s+1 copies of (2,1) and 2s copies of (1,2) obey the cap, but the path with labels 2,1,0,-1,0,... collects all remaining boundary weight and sums to k+1.",
    "compute": "Enumerate parity-allowed arrays through size 8s+6, beyond twice the weight of these examples. For every size N, tally path-only and cap-only arrays separately. Check path membership by propagating maximum sums row by row from the two adjacent predecessors, including labels -1 and 0; labels above N+2n cannot occur on a path meeting a nonzero entry.",
    "progress_signal": "An individual array is not a counterexample. Unequal path-only and cap-only tallies at the same N are an exact certificate: their signed difference is precisely the conjectured coefficient discrepancy."
  }
]
