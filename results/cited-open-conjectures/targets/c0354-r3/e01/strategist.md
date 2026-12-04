[
  {
    "idea": "Use five shared coordinates to switch both thresholds. Start at (n,p,q)=(29,2,2), with two private blocks of size 12 and a five-bit trace s.",
    "why": "The best disjoint product leaves one bit unused because of parity. A shared trace can lower the intersection threshold when its occupied bits guarantee common ones, and lower the omission threshold when its vacant bits guarantee common zeros. The question is whether those gains outweigh the traces where a threshold must rise.",
    "compute": "Enumerate all increasing, 2-intersecting families H,J on five bits by their minimal masks. Write d_H(s)=1[sᶜ∈H]−1[s∈H], with complements inside the five bits. On trace s require at least a_s=7+d_H(s) ones in the first block and b_s=7+d_J(sᶜ) zeros in the second. With T(d,h)=Σ_{i=h}^d binom(d,i), the exact size is Σ_s T(12,a_s)T(12,b_s). For all three searches use the product benchmark P=max_{p≤m≤n−q} M(m,p)M(n−m,q), where M(d,t)=2^(d−e)T(e,(e+t)/2) and e=d−((d−t) mod 2). Here P=2·6476²=83,877,152.",
    "progress_signal": "Return the minimal masks of H,J and the integer excess over 83,877,152. Certify a positive excess by checking all 32² trace pairs s,t, including equal traces: the exact pair minima are |s∩t|+max(0,a_s+a_t−12) common ones and |sᶜ∩tᶜ|+max(0,b_s+b_t−12) common zeros. Equality is not a counterexample."
  },
  {
    "idea": "Look for a profitable exchange between two products on nonnested partitions at (36,2,6) and (38,3,5).",
    "why": "Several new sets may conflict with the same old sets. Thus every individual insertion can look unprofitable even when a group of insertions yields a strict gain. This is an exact weighted Hall-deficiency test, not a local-search heuristic.",
    "compute": "Take an optimal Katona product A with intersection block X. Form a second Katona product B with intersection block X′, testing admissible sizes within two of |X| and 1≤|X∖X′|,|X′∖X|≤4. Group sets by their counts u_i in the four Venn cells of sizes d_i; a profile has weight ∏_i binom(d_i,u_i). Join profiles u in B∖A and v in A∖B if Σ_i max(0,u_i+v_i−d_i)<p or Σ_i max(0,d_i−u_i−v_i)<q. These are exact conflict tests. A single integer min-cut per partition pair maximizes weight(S)−weight(N(S)) over profile subsets S on the B side.",
    "progress_signal": "A positive deficiency gives the explicit family (A∖N(S))∪S of size P+weight(S)−weight(N(S)), interpreting profiles as whole orbits. Save the four cell sizes and selected profiles; their binomial weights and conflict tests independently certify the gain. A saturating flow is a negative result for that exchange."
  },
  {
    "idea": "Let the intersection block move with the set size: use different nested prefixes for low, middle, and high ranks at (48,6,8).",
    "why": "For sets of ranks k,l, both requirements reduce to |F∩G|≥t_kl=max(p,k+l−n+q). Low ranks are controlled by intersection and high ranks by omission. A low–high pair can therefore tolerate different prefix lengths even when two sets on the same rank cannot.",
    "compute": "Use slices L(k,m,h)={F: |F|=k, |F∩[m]|≥h}. Two nonempty slices at ranks k,l are cross-compatible exactly when h_k+h_l−max(m_k,m_l)≥t_kl: their minimum intersection is max(0,k+l−n,h_k+h_l−max(m_k,m_l)). The crossover rank is 23. For r=1,…,6 enumerate three even prefix lengths in [6,40], one each for k≤23−r, k≥23+r, and the intervening ranks. On the outer bands set h_k=ceil((m_k+t_kk)/2); skip empty slices and discard incompatible outer pairs. On each middle rank take the least self-compatible threshold satisfying every outer-pair inequality. Check all remaining pairs, including equal ranks.",
    "progress_signal": "The certificate is the table of nonempty (k,m_k,h_k), its minimum pair-inequality margin, and the exact size Σ_k Σ_{i≥h_k} binom(m_k,i)binom(n−m_k,k−i). A nonnegative margin and size strictly above P refute the conjecture; a tie or deficit only bounds this three-band construction."
  }
]
