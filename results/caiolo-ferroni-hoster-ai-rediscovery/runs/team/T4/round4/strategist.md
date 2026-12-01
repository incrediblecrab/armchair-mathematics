[
  {
    "id": "H1",
    "idea": "Test duals of ternary rank-4 configurations in which two planar point sets are glued along their line at infinity. Change only the matching of affine directions.",
    "why": "Every line joining points from opposite affine patches has exactly two points, so twisting the matching preserves the entire line-size histogram. A plane crossing both patches, however, pairs affine lines of matching direction. Aligning two rich directions changes which large lines lie in large planes, a dependency absent from the rank-3 search.",
    "compute": "In F₃⁴ let L be the four projective points of span(e₁,e₂). Take N on L together with the points represented by e₃+a and e₄+gb, for a∈A, b∈B in F₃². Use one affine-equivalence representative of each 4-, 5-, or 6-point patch, require |A|+|B|≤11, and try every g∈GL₂(3). Enumerate dual flats X by testing whether N restricted to E−X has no coloops. Their ranks are |X|−4+r_N(E−X). Compute H* of N* by Propositions 4.6–4.7.",
    "progress_signal": "Retain A,B,g and the exact polynomial P=H* if Sturm counts fewer real roots of P/gcd(P,P′) than its degree. Short of that, two twists with identical line- and plane-size histograms but different P would isolate an incidence effect worth pursuing."
  },
  {
    "id": "H2",
    "idea": "Choose several hyperplane mergers over the same nonpaving truncation to drive a rank-6 gamma discriminant below zero.",
    "why": "A proper flag meets at most one hyperplane, so compatible mergers contribute additively to the gamma polynomial. A merger containing the K₄ graphic matroid changes different lower flags from one containing mostly independent points; the corrections need not follow the single direction seen in circuit-hyperplane packing.",
    "compute": "Let N=M(K₄)⊕U₂,₃⊕U₄,₄ and start with its rank-6 truncation. Select proper N-flats B of rank 6 or 7 with r_N(B∩C)≤4 for distinct selections. Take as bases the independent 6-sets of N contained in no selected B: this replaces the rank-5 flats inside each B by one hyperplane, leaving lower flats fixed. Use Theorem 4.9 to compute the baseline G₀ and each single-merger correction Δ_B once per symmetry orbit. Enumerate compatible pairs and triples, testing G=G₀+ΣΔ_B=a+bt+ct².",
    "progress_signal": "A selection with b²−4ac<0 certifies nonreal zeros of the exact polynomial a(1+x)⁵+bx(1+x)³+cx²(1+x). If none fails, seek a rational u<0 for which the LP maximum of G₀(u)+Σz_BΔ_B(u) is negative, subject to z_B≥0 and Σ_{B⊇F}z_B≤1 for each rank-5 flat F. A rational upper-bound certificate would exclude all compatible packings, not just triples."
  },
  {
    "id": "H3",
    "idea": "Search intermediate monomial arrangements with only some coordinate hyperplanes present, treating the number of phases as an unbounded parameter.",
    "why": "A coordinate with its own hyperplane can be forced to zero alone; an unmarked coordinate cannot. Increasing the phase count instead favors flags that first impose relative phases among many nonzero coordinates. These two changes weight different flags, so common root separation at the fully marked endpoint need not persist.",
    "compute": "For 7≤r≤10 and 1≤k<r take the complex vector matroid on e_i for i≤k and e_i−ζᵃe_j for i<j, 0≤a<m, with ζ a primitive mth root and m≥2. Count flags by coarsening partitions with a zero block: a singleton zero block must be marked; merging b nonzero blocks into one nonzero block has m^(b−1) choices. Group states by the number of nonzero blocks, the number of unmarked singleton blocks, and whether the zero block is empty. Compute G(t,m) by Theorem 4.9. Its degree in m is at most r, since each phase exponent is bounded by the rank jump, so r+1 integer evaluations suffice for exact interpolation.",
    "progress_signal": "Use the leading coefficient and square-free discriminant in t to partition the m-axis; Sturm-test one integer in each regular interval containing integers and check exceptional integers separately. A failure supplies r,k,m, the exact H*, and a square-free Sturm deficit. An all-m exclusion for the intermediate cases would strengthen the existing evidence, which favors the conjecture."
  }
]
