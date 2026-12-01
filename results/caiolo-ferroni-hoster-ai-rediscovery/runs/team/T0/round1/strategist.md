[
  {
    "id": "H1",
    "idea": "Tune two hyperplane sizes in rank 5 or 6. On E={0,...,n−1}, mark B={0,...,h−1} and the first m lexicographic r-subsets C satisfying sum(C) ≡ 0 mod n and |C∩B| ≤ r−2. Take as bases the r-subsets contained in no marked block. Distinct blocks meet in at most r−2 elements, so this defines a paving matroid.",
    "why": "Write H*(x)=(1+x)^(r−1)G(x/(1+x)^2). In these ranks G(t)=a+bt+ct². The paper's nonmatroid example has (a,b,c)=(4,19,23), just across the boundary b²−4ac=−7. Changing hyperplane sizes changes the flag counts contributing to b and c differently. Matroid positivity excludes positive zeros; a nonreal zero of G lifts to a nonreal zero of H*.",
    "compute": "Scan r+3 ≤ n ≤ 32 and r+1 ≤ h ≤ n−2. There is one size-h hyperplane, m size-r hyperplanes, and binom(n,r−1)−binom(h,r−1)−rm ordinary hyperplanes. Every j-subset for j ≤ r−2 is a flat. Count nested subsets by binomial coefficients, invert the flag counts, and apply Theorem 4.9. Since a,b,c are affine in m, minimize D(m)=b²−4ac over all prefix lengths by checking the endpoints and the integers bracketing any interior vertex.",
    "progress_signal": "Report (r,n,h,m), the exact H*, and D(m)<0 for a counterexample. Nonnegative minima instead rule out every paving matroid with a tested hyperplane-size profile, not just the chosen representatives."
  },
  {
    "id": "H2",
    "idea": "Truncate the direct sum PG(a−1,2) ⊕ PG(b−1,q) to rank r, with 3 ≤ a,b ≤ 6, r in {7,8}, and r<a+b. Treat the second field order q as a parameter rather than sampling a few geometries.",
    "why": "Truncation sends several different pairs of subspace dimensions to the same top flat. Flags reaching that top through the binary block and through the q-block have different multiplicities. Their mixture tests whether real-rootedness survives this imbalance; the resulting gamma polynomial is still only cubic.",
    "compute": "Proper flat types are (i,j) with i+j<r. A fixed type (i,j) contains [i choose u]_2 [j choose v]_q flats of type (u,v), using Gaussian binomials. For the top use (a,b) for multiplicities but r for rank. Apply Propositions 4.6–4.7 over Z[q,x] to obtain H* and its cubic G(t;q). Isolate the sign intervals of disc_t(G) on q ≥ 2 by exact univariate root isolation, checking degree drops separately.",
    "progress_signal": "A negative interval containing a prime power gives explicit parameters: specialize there and report H* and its negative integer cubic discriminant. Conversely, certified nonnegativity with degree drops checked settles an infinite family for each passing (a,b,r)."
  },
  {
    "id": "H3",
    "idea": "Stretch two elements of the Vámos matroid in series. Specify its rank-four core V by four labeled pairs A,B,C,D: the only nonbases of size four are A∪B, A∪C, A∪D, B∪C, B∪D. Replace distinct elements e,f by series classes of lengths s,t, equivalently by making parallel copies in V* and dualizing back.",
    "why": "Rank four cannot itself fail because its gamma polynomial is linear. Stretching raises the rank to s+t+2 and changes the size of each old circuit according to whether it contains e, f, both, or neither. Thus the placement of the overlapping dependencies, rather than just their number, can affect higher gamma coefficients.",
    "compute": "Test every inequivalent placement of e,f for 2 ≤ s,t ≤ 4. For an occupancy vector u of the eight classes of sizes ℓ_i, put C={i:u_i=ℓ_i}; then rk(u)=sum(u_i)−|C|+rk_V(C). Retain u as a flat exactly when every available single-coordinate increment raises rank. Below v its multiplicity is the product of binom(v_i,u_i). This gives at most 1600 states per case for Propositions 4.6–4.7. From the resulting G compute the Hermite matrix K_ij=p_(i+j), where p_k are its exact Newton sums and 0 ≤ i,j < deg G.",
    "progress_signal": "Report (e,f,s,t), the exact H*, and a negative principal minor of K. If all roots of G were real, K would be a Gram matrix, so that minor alone certifies failure. Nonnegative principal minors throughout instead certify the full two-class stretch grid."
  }
]
