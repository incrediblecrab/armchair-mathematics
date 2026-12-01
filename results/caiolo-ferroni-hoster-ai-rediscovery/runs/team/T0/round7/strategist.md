[
  {
    "id": "H1",
    "idea": "Glue two non-Pappus planes and a uniform plane along one point, then delete that point. This gives a rank-seven family with an unbounded line-incidence parameter but only a cubic gamma polynomial G.",
    "why": "In the non-Pappus plane N with three-point lines 123, 456, 157, 247, 168, 348, 269, 359, point 1 lies on three such lines and point 7 on two. A pair can therefore span the gluing point in different numbers of ways in the two copies; in U(3,s) it takes three private points. Flags distinguish which petal spans the point first.",
    "compute": "Identify ports 1 of the first N, 7 of the second N, and p of U(3,s), for s≥4. After deleting the port, the rank of X is Σ r_i(X_i)−max(0,b−1), where b counts petals whose section X_i spans its port. Compute G from flat flags at s=4,5,6. Each proper flat section in the uniform petal has at most two points, so an entire flag distinguishes at most two private labels: every gamma coefficient is polynomial of degree at most two in s. Interpolate, check at s=7, and isolate the real roots of the cubic discriminant as a polynomial in s. Repeat with line 789 restored in either copy as a Pappus control.",
    "progress_signal": "An integer s with cubic discriminant <0 gives a witness: report the port choices, s, and H*(x)=(1+x)^6 G(x/(1+x)^2). Conversely, certifying nonnegative discriminant and nonzero cubic leading coefficient for every integer s≥4 excludes the whole family, not just sampled sizes."
  },
  {
    "id": "H2",
    "idea": "Search the intermediate monomial arrangements: in rank r=7,8 take all columns e_i−ζ^a e_j for i<j and 0≤a<m, but retain coordinate columns e_i only for i≤k. Here ζ is a primitive m-th root, m≥2, and 1≤k<r.",
    "why": "A marked coordinate can be forced to zero alone. An unmarked coordinate can be forced to zero together with another coordinate by two incompatible phase equations, but not alone. This changes which early steps of a flag are possible, while m independently changes the number of ways to merge blocks without forcing them to zero.",
    "compute": "Count flags symbolically in m, without constructing cyclotomic matrices. An intersection is a zero block plus a partition of the remaining coordinates with relative phases in each block. The zero block may be empty, a marked singleton, or any set of size at least two. Merging j blocks into one surviving block has m^(j−1) phase choices; absorbing them into the zero block has one. Group states by the counts of unmarked singleton blocks and other surviving blocks, and whether the zero block is empty. Apply Theorem 4.9 to the resulting flag counts and compute the cubic discriminant of G for each (r,k).",
    "progress_signal": "Isolate the discriminant roots in m and test the integer-containing sign intervals, checking degree drops separately. A negative discriminant at an explicit integer m, together with the exact H* reconstructed from G, settles the question. Exclusion for all m≥2 at both ranks would strengthen the existing evidence favoring the conjecture."
  },
  {
    "id": "H3",
    "idea": "Compare the triangle-boundary matroids of two overlapping triangulated projective planes over F₂ and Q, using exactly the same faces and contractions in both fields.",
    "why": "The ten faces of one projective plane form a circuit over F₂ but are independent over Q. Two copies sharing five faces give overlapping characteristic-dependent circuits. Additional bridge faces can complete tetrahedron boundaries in both fields, providing a control for dependencies unrelated to torsion.",
    "compute": "Take T={123,124,135,146,156,236,245,256,345,346}, its copy with 6 replaced by 7, and face 125. Add faces i67 for each subset of at most three indices i∈{1,2,3,4,5}. Use oriented edge-by-triangle boundary columns and contract 123,245,345. This leaves at most 16 columns in each of 26 masks per field. Enumerate flats from exact subset ranks, compute H* by Propositions 4.6–4.7, and Sturm-count the negative roots of the square-free part of G.",
    "progress_signal": "A Sturm count smaller than the square-free degree certifies a nonreal pair, since G has positive constant term and nonnegative coefficients. Report the field, mask, exact H*, and Sturm variations. If all pass, a matched equal-rank mask with two negative gamma roots within a factor of 1.1 in only one field, certified by rational isolating intervals, would justify testing larger bridge masks without mistaking a near collision for a counterexample."
  }
]
