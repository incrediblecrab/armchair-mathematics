[
  {
    "idea": "Test sparse orbital graphs of PSL(2,p), including unions of two orbital relations rather than just catalogued graphs.",
    "why": "Changing adjacency on the same coset space can merge stabilizer orbits into distance layers. A sharp drop in the forward neighbor count b_i can then occur before the final two layers. The p=17 action on cosets of S4 includes the diameter-seven Biggs–Smith graph as a check that this search reaches the relevant range.",
    "compute": "Take p in {7,11,13,17,19,23} and one H from each subgroup conjugacy class isomorphic to A4, S4 or A5. On G/H join xH to yH when x⁻¹y lies in D. Try unions of one or two sets HgH ∪ Hg⁻¹H, excluding H and retaining valency at most 12. BFS from H suffices by transitivity: reject disconnected graphs, d<5, and layers with nonconstant inward, lateral or outward counts. Isolate the second-largest root of the layer characteristic polynomial by Sturm counts and compute u_i by (7).",
    "progress_signal": "For each eligible interior i, test M_e=i²(1−u_e)−e²(1−u_i) at e=d−1,d. Both signs must be strictly positive for the same i. Save p, subgroup generators, double-coset representatives, the intersection array and the exact signs so the graph and certificate are reproducible."
  },
  {
    "idea": "Search binary cyclic-code quotients for a jump in the fraction of a distance layer detected by a minimum-weight dual character.",
    "why": "Distance in the quotient is minimum representative weight, not Hamming weight. Identifying words can change the outer layers unevenly. Here the proposed jump can be measured by integer counts directly, independently of the cosine recurrence.",
    "compute": "For n in {15,21,23,31}, enumerate monic divisors g of xⁿ−1 over F₂ with 5≤deg(g)≤13. On F₂[x]/(g), use the n residues xʲ, 0≤j<n, as additive generators; skip zero or repeated generators. BFS from zero and verify distance-regularity on every layer by translation. For d≥5 choose a nonzero binary linear functional ℓ minimizing the number w of generators on which it is 1. Fourier diagonalization gives θ₁=n−2w. In layer L_i count N_i vertices with ℓ=1; averaging the character over L_i gives u_i=1−2N_i/|L_i|.",
    "progress_signal": "An exact hit is one eligible interior i with i²N_e|L_i|>e²N_i|L_e| for both endpoints e. The data (n,g,ℓ), the minimum w, the intersection array and the layer counts certify the result without algebraic-number approximations."
  },
  {
    "idea": "Test Hermitian forms graphs for a late two-step score reversal caused by their negative-base rank parameters.",
    "why": "Unlike the rectangular bilinear forms graphs already excluded, the second adjacency eigenvalue comes from character rank two, not rank one. The inward neighbor counts depend on rank parity, so the positive geometric-sum argument from the log does not transfer directly.",
    "compute": "Use n×n Hermitian matrices over F_(q²), adjacent at rank-one difference, for 5≤n≤32 and q in {2,3,4,5,7,8,9}. Distance is rank difference and d=n. Use b_i=(q^(2n)−q^(2i))/(q+1) and c_i=q^(i−1)(q^i−(−1)^i)/(q+1) for i≥1, with c_0=0. The rank-t character eigenvalue is ((−1)^t q^(2n−t)−1)/(q+1), so t=2 gives θ₁. Compute all scores by (7) in rational arithmetic; no matrix enumeration is needed.",
    "progress_signal": "First test T_i>T_(i+2) throughout the eligible interior. If there is no such reversal, following each parity to its endpoint rules out the entire tested grid. A reversal alone is only a lead: report a counterexample only if one interior score strictly exceeds both endpoint scores at an explicit (n,q)."
  }
]
