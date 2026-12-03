[
  {
    "idea": "Look for a rank-polynomial failure in a four-direction affine line arrangement, coned with singleton part z=0. Use red lines x=a, y=b and blue lines x+y=c, x+q y=d, with offsets in sets X,Y,C,D respectively.",
    "why": "The three parts are independent because no red direction is blue. Niceness reduces to two exact incidence tests: every red-red crossing lies on exactly one blue line, and every blue-blue crossing lies on exactly one red line. This makes it cheap to search for arrangements where neither color can be peeled away by safe deletions.",
    "compute": "Take q in {-1,2,3/2,3} and each offset set a nonempty subset of {-2,-1,0,1,2}. At each (a,b) require exactly one of a+b in C and a+q*b in D. At each blue crossing require exactly one of (q*c-d)/(q-1) in X and (d-c)/(q-1) in Y. For survivors, enumerate chamber sign masks from the sectors at affine vertices and their antipodes; compute every base's Hamming-distance histogram.",
    "progress_signal": "Prioritize survivors in which every affine line contains a crossing of the opposite color. A certificate is the offset tuple and, for every base up to antipodes, one coefficient differing from (1+t)(1+...+t^(|X|+|Y|))(1+...+t^(|C|+|D|)). Lack of a safe element alone is not a certificate."
  },
  {
    "idea": "Test whether a 12-hyperplane rank-four subarrangement of F4 has bases with the required polynomial, but none of those bases gives a lattice.",
    "why": "This targets the conjunction directly: finding a base with the right histogram is not enough. F4 supplies candidates beyond type B and permits exact chamber enumeration for every subset from the same 1,152 sign masks.",
    "compute": "Use the 24 normals e_i, e_i±e_j (i<j), and (1,±1,±1,±1). Search 12-subsets up to Weyl symmetry. Filter by integral characteristic roots, then verify a partition by transversal determinants and the singleton test on every nonempty flat. Obtain all regions by restricting and deduplicating the signs of the signed permutations of (2,4,8,s), s in {9,12,16}: these sample the three F4 chambers inside the positive increasing-coordinate B4 chamber. Only test joins for bases whose entire histogram matches.",
    "progress_signal": "For each polynomial-matching base, seek two regions with two distinct minimal common upper bounds under separation-set inclusion. The normals, nice partition, and a table giving either a coefficient mismatch or such a join witness for every base orbit certify failure."
  },
  {
    "idea": "Amplify a discrepancy on one side of a singleton hyperplane by gluing two or three copies of a rank-three arrangement along that hyperplane.",
    "why": "A seed's full rank polynomial can factor even when the histogram on the positive side of its singleton does not. Gluing multiplies the one-sided histograms before adding the antipodal contribution. Niceness survives: keep the shared singleton and give each copy private blocks. Transversals are independent modulo the shared normal; a flat missing the singleton inherits a singleton from any copy it meets.",
    "compute": "For seeds, test 9–12 element subsets of the 15 normals (i,j,1) for i,j in {-1,0,1}, together with (1,0,0),(0,1,0),(1,±1,0),(2,±1,0). Verify nice partitions with singleton e and other block sizes a,b. Write e=z and use private coordinates (x_i,y_i) for each copy. Put Q=(1+...+t^a)(1+...+t^b). For every chamber B on z>0 compute its distance histogram U_B to chambers on that side. Skip seeds with some U_B=Q for this polynomial-only test.",
    "progress_signal": "For k=2,3 enumerate products D of k one-sided histograms, allowing repetition. With N=1+k(a+b), the exact full polynomial is D(t)+t^N D(1/t): positive-side chambers are independent tuples, and negative-side chambers are their antipodes. If no product gives (1+t)Q^k, the seed normals, partition, k, and complete one-sided histogram table certify failure for every glued base without constructing the large poset."
  }
]
