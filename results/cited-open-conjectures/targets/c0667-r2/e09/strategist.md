[
  {
    "idea": "Search the missing diameter at the k=5 versus k=6 transition. At n=27 and 28 those comets have diameters n−9 and n−11; test noncomets of diameter d=n−10.",
    "why": "The intermediate diameter leaves exactly nine vertices off a diametral path. That odd budget cannot be split into two identical leaf clusters, but it might allow two differently shaped ends to balance without shortening the path by another edge.",
    "compute": "Start with a path of d edges and attach two leaves to each penultimate vertex. Distribute the remaining five vertices as arbitrary rooted forests attached anywhere on the original path. Keep diameter d and deduplicate by tree isomorphism. For each order, use exact dyadic inertia to bracket the minimum over every legal comet parameter, including k=0, in [L_n,U_n]. Use the same eigenvalue counts to compare candidates.",
    "progress_signal": "Report the best tree in this diameter slice and a certified interval for its gap divided by the best comet gap. A ratio strictly below one, with the attachment list and dyadic eigenvalue counts, is a counterexample; a lower endpoint above one excludes the slice."
  },
  {
    "idea": "Test a three-arm tree in which both leading eigenvectors are symmetric under exchange of two arms, rather than using the antisymmetric eigenvalue as λ₂.",
    "why": "Two identical short broom arms have an antisymmetric mode that vanishes at their junction. Leaves added at the junction leave that mode fixed but move the symmetric mode. The latter could nearly coincide with a mode on a third, more distant hub. This tests a different crossing from constructions that pin λ₂ itself.",
    "compute": "From a junction grow two paths of a edges ending in hubs with b leaves each, a third path of t edges ending in a hub with k leaves, and s leaves at the junction. Take n=31…37, a=2…6, b=3…8, k=4…10, s=0…3, and t=n−1−2(a+b)−k−s≥3. Compute the integer orbit quotient for the symmetric sector. The largest odd eigenvalue is exactly the Perron root of one short arm after deleting the junction. Keep cases where the second quotient eigenvalue strictly exceeds that root; then both leading eigenvalues come from the quotient.",
    "progress_signal": "Identify the parameter tuple with the smallest certified gap ratio among the retained cases, or certify that none pass the sector test. Require a gap upper bound below L_n, not merely two close quotient roots."
  },
  {
    "idea": "Search same-floor edge centers where the squared radius of one half exceeds its maximum degree by at least one. Test the 14+15 and 15+15 splits at orders 29 and 30, with distinct half radii.",
    "why": "Such a half gets its spectral radius from several branching vertices rather than one dominant star. It violates the degree-locking conclusion used above spectral radius four. Requiring distinct radii with the same floor also separates this search from both the mixed-floor and equal-radius censuses.",
    "compute": "Enumerate unrooted halves of orders 14 and 15. Index their Perron roots r by certified intervals; pair only distinct roots with the same floor of r², with r²≥Δ(H)+1 on at least one side. At an edge center both roots lie between λ₂ and λ₁, so reject |r₁−r₂|≥U_n before enumerating ports. For each inequivalent port u compute its squared Perron weight as χ_(H−u)(r)/χ′_H(r). Lemma 6.2 rejects weight products p₁(u)p₂(v)≥U_n. Isolate the top two roots of χ_Aχ_B−χ_(A−u)χ_(B−v) for survivors.",
    "progress_signal": "Count pairs surviving the radius test and port pairs surviving the weight test. Zero survivors excludes this edge-center sector for the stated splits. A survivor needs explicit halves and ports plus a certified joined-gap upper bound below L_n."
  }
]
