[
  {
    "idea": "Test rank-6 paving matroids obtained by shrinking selected octads of the Witt design S(5,8,24).",
    "why": "The paper’s nonmatroid example has Γ(y)=4+19y+23y², with discriminant −7. This family targets the same quadratic obstruction: two independently adjustable hyperplane sizes change the rank-5 flag counts while leaving every lower rank unchanged.",
    "compute": "Order the 759 octads lexicographically in the standard extended binary Golay code. Keep the first a intact, remove the largest point from each of the next b, and discard the rest. Declare these blocks and all uncovered 5-sets to be hyperplanes. This defines a paving matroid because each 5-set belongs to exactly one hyperplane. The numbers of hyperplanes of sizes 8, 7, 5 are a, b, C(24,5)−56a−21b. Below each hyperplane every subset of size at most 4 is a flat. Thus every flag count, and hence Γ by Theorem 4.9, is affine in (a,b): compute it at (0,0), (1,0), (0,1), then screen all 289180 pairs with a+b≤759.",
    "progress_signal": "Report the minimizing pair for γ₁²/(γ₀γ₂). A value below 4 gives an explicit matroid and negative integer discriminant; a minimum at least 4 rules out the entire grid."
  },
  {
    "idea": "Scale the four-block Vámos polymatroid to ranks 8 and 12, then enlarge two inequivalent blocks independently.",
    "why": "Five pairs of blocks have rank 3 but the sixth has rank 4. This Ingleton obstruction survives scaling, so the search tests nonrepresentable incidence patterns absent from the projective gluings. Enlarging a block in the exceptional pair need not affect flags like enlarging one outside it.",
    "compute": "On blocks 1–4 set p(∅)=0, p(i)=2, p(34)=4, p(ij)=3 for other pairs, and p(S)=4 for |S|≥3. Take k=2,3 and block sizes n=(2k+s,2k,2k+t,2k), independently s,t∈{0,k,2k}. The integral polymatroid expansion gives matroid rank R(v)=min_S(k p(S)+Σ_{i∉S}v_i) for a subset with block counts v. Its type is flat exactly when every available one-point addition raises R. Apply the log’s K recurrence to flat types: the number of superflats of type w≥v is ∏ᵢ C(nᵢ−vᵢ,wᵢ−vᵢ). The largest instance has only 8281 candidate types.",
    "progress_signal": "For each (k,s,t), compute Q=Γ/gcd(Γ,Γ′). A Sturm count on (−∞,0) below deg Q certifies failure, since Γ has positive constant term and nonnegative coefficients. Retain the parameter triple, integer Γ, and endpoint sign variations."
  },
  {
    "idea": "Test cographic matroids of K₃,₄ with one missing cross edge and chords placed either near or away from that defect.",
    "why": "At fixed edge count and rank, chord placement changes which cycles can be nested inside bridgeless subgraphs. Every graph still contains K₃,₃, so its bond matroid is not a graphic matroid already accessible through the complete-graph tests.",
    "compute": "Delete the edge joining the first vertex of each part. Add any two or any four of the nine possible within-part edges. This gives 162 labeled cases of cographic rank 7 or 9, with at most 32768 edge masks each. Enumerate bridgeless masks B, allowing isolated vertices: precisely their complements F are cographic flats, of rank |F|+1−c(V,B), where c counts all components. Strict bridgeless submasks of B give exactly the superflats needed by the downward K recurrence.",
    "progress_signal": "Screen rank 7 by the cubic discriminant and rank 9 by square-free Sturm counts. For any failure, record the added edges and integer Γ, then verify H* independently by Möbius inversion on the ungrouped flat masks."
  }
]
