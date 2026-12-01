[
  {
    "id": "H1",
    "idea": "Delete hyperplanes with overlapping dependencies from PG(5,q). For a simple graph G on vertices 0,…,6, set x₀=0 and retain the projective points satisfying xᵢ≠xⱼ on every edge. Start with two triangles sharing an edge, then K₄ and K₇, adding isolated vertices as needed.",
    "why": "The logged maximum still favors the conjecture: 4ac/b²<0.71, versus failure above 1. Its four deleted normals were independent. Cycles sharing an edge introduce dependencies that cannot be modeled by two separate pencils, while leaving the flag counts exactly computable.",
    "compute": "For h=|E(G)| and q>h, write the chromatic polynomial as χ_G(z)/z=Σⱼwⱼz^(6−j). By inclusion-exclusion and the retained-span lemma, the number of rank-k flats for k>0 is Nₖ=Σⱼwⱼ[6−j choose k]_q. A flag starting at rank k has Nₖ choices there; each step i→j contributes [6−i choose j−i]_q. Apply flag inversion and Theorem 4.9 to obtain Γ=a+bt+ct². Cache by chromatic polynomial across seven-vertex graphs with overlapping cycles and isolate the real roots of Δ(q)=b²−4ac.",
    "progress_signal": "A negative-sign interval containing a prime power q>h gives an explicit G,q: report the integer Δ<0 and H*(x)=a(1+x)⁵+bx(1+x)³+cx²(1+x). Otherwise, exact sign intervals can exclude every q>h for an entire chromatic-polynomial class, without claiming anything for q≤h."
  },
  {
    "id": "H2",
    "idea": "Relax circuit-hyperplanes in the rank-r binary spike with legs {aᵢ,bᵢ}, where aᵢ=eᵢ and bᵢ=eᵢ+1 over GF(2), with 1 the all-ones vector. Make the first k transversals having an odd number of bᵢ's, in lexicographic order, into additional bases.",
    "why": "Each odd transversal is a circuit-hyperplane. Relaxing it keeps the four-element circuits between legs but replaces one coatom by r Boolean coatoms. Thus k changes the top-rank flags without changing the lower flats. The resulting polynomials lie on a line, and real-rootedness need not persist between two real-rooted endpoints.",
    "compute": "For r=7,…,12 compute the unrelaxed H* by counting flags by type: the nonempty proper flats are partial transversals of sizes 1,…,r−2, unions of 1,…,r−2 whole legs, and odd transversals. In Theorem 4.9, pairing flag terms with and without rank r−1 shows that each relaxation adds the Boolean Eulerian polynomial Aᵣ(x): only chains through the replaced coatom change. Test H*₀+kAᵣ for every integer 0≤k≤2^(r−1), using its Γ-polynomial.",
    "progress_signal": "For Q=Γ/gcd(Γ,Γ′), a Sturm count on (−∞,0) smaller than deg Q certifies a nonreal pair, since Γ has positive constant and nonnegative coefficients. Report r,k, the exact H* and the Sturm variations. If there is no hit, an exact common interlacer for the two endpoint Γ-polynomials would explain why every relaxation count at that rank passes."
  },
  {
    "id": "H3",
    "idea": "Truncate a partition matroid with three unequal block capacities. On disjoint blocks of sizes n₁,n₂,n₃, declare I independent exactly when |I|≤r and its block counts are at most (2,3,5). Test r=7,8,9.",
    "why": "Truncation replaces all product flats of total rank at least r with one top. Enlarging the rank-2 block creates more lines of flags through individual points; enlarging the rank-5 block instead increases the multiplicities of several successive flag ranks. The two effects can be varied independently to look for a collision in a cubic or quartic Γ, beyond the logged quadratic searches.",
    "compute": "Use nᵢ=cᵢ+sᵢ with c=(2,3,5) and independently sᵢ∈{1,4,16,64,256}. There are at most 72 proper-flat types: each coordinate is either a subset of size below capacity or the entire block. Count subflats of each type by products of binomial coefficients, then compute F* and H* by Propositions 4.6–4.7 and run square-free Sturm tests on Γ. Also compute the rank-7 slice (n₁,n₂,n₃)=(18,4,5+s) symbolically; Γ is cubic there.",
    "progress_signal": "Report any failing block sizes with the exact H* and Sturm deficit. On the symbolic slice, a negative cubic discriminant at an integer s≥1 is sufficient. Conversely, proving that discriminant nonnegative for all s≥1, checking any degree drops separately, excludes an infinite family rather than just the grid."
  }
]
