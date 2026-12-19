[
  {
    "idea": "Mix two tied optimal products rather than perturbing just one. Start at (n,p,q)=(27,2,2). Let P_a require at least a/2+1 ones in the first a positions and at least (n−1−a)/2+1 zeros in the last n−1−a positions, leaving one bit free. Search inside P_12 ∪ P_14.",
    "why": "Both products have size 20,541,872. A hybrid beats them exactly when some collection of new sets from one product conflicts with fewer sets than it adds to the other. This can be tested by one minimum cut, without guessing the collection.",
    "compute": "For all three searches use the integer benchmark M=max_m K(m,p)K(n−m,q), over p≤m≤n−q, where d=m−((m−t) mod 2) and K(m,t)=2^(m−d) Σ_{j=0}^{(d−t)/2} binom(d,j). Group sets by counts in the common refinement of the two product partitions. Build a bipartite graph on types exclusive to opposite products, weighted by products of binomial coefficients. For types s,t in blocks of sizes m_i, join them if I=Σ_i max(0,s_i+t_i−m_i)<p or O=Σ_i max(0,m_i−s_i−t_i)<q. Subtract a minimum-weight vertex cover from the union. Repeat with P_14,P_16 at n=31 and P_16,P_18 at n=35.",
    "progress_signal": "At n=27 the target is at least 20,541,873. Output the retained type list, its integer weight, and the minima of I and O over all retained type pairs, including equal types."
  },
  {
    "idea": "Split by set size and give low- and high-rank members unequal quotas. Test (n,p,q)=(29,3,3) and (35,4,4), with low ranks defined by |S|≤s=floor((n+p−q)/2).",
    "why": "Two low sets need only a witness for p-intersection: the rank cap then gives q common omissions. Two high sets need only a witness for q common omissions. Only mixed pairs need both witnesses explicitly, and their quotas need not be divided equally.",
    "compute": "Take C=[c], D=[n]\\C, d=n−c. Low sets must have at least (a+p)/2 ones in [a], at least u ones in C, and at most v ones in D. High sets must have at least (b+q)/2 zeros in the last b positions, at least c+p−u ones in C, and at most d−q−v ones in D. Thus every mixed pair shares at least p ones in C and q zeros in D. Sweep p≤c≤n−q, p≤u≤c, 0≤v≤d−q. For each triple maximize the low count over admissible a and the high count independently over admissible b. Each count uses at most three consecutive blocks: tabulate binomial weights by counts in C and D, then take cumulative sums for the quota queries.",
    "progress_signal": "Record the largest low count plus high count minus M. A positive value gives a certificate consisting of (n,p,q,a,b,c,u,v), the two disjoint rank counts, and the low–low, high–high and mixed-pair inequalities."
  },
  {
    "idea": "Use five shared coordinates to decide when either large block may relax its threshold by one. Test the asymmetric cases (n,p,q)=(35,2,6) and (39,3,7).",
    "why": "Two traces can both receive a one-layer discount if they already share two ones. A trace disjoint from a discounted trace must instead pay one extra layer. Applying this rule independently to common zeros lets the same five bits serve both constraints without assigning each bit a fixed role.",
    "compute": "Partition into X,Z,Y of sizes a,5,b with a+b=n−5, a≥p+2, b≥q+2 and a≡p, b≡q modulo 2. Enumerate the 7,581 up-sets on Z and retain the 2-intersecting ones. For each retained L set e_L(s)=−1 if s∈L, +1 if s is disjoint from some member of L, and 0 otherwise. For an ordered pair L,J and trace s on Z, require A_s=(a+p)/2+e_L(s) ones in X and B_s=(b+q)/2+e_J(Z\\s) zeros in Y, both as lower bounds. With H_m(r)=Σ_{i=r}^m binom(m,i), the exact size is Σ_s H_a(A_s)H_b(B_s). Sweep all admissible splits and all retained pairs.",
    "progress_signal": "For a size above M, output the minimal members of L and J and the split. Verify all 32² trace pairs directly: |s∩t|+max(0,A_s+A_t−a)≥p and |Z\\(s∪t)|+max(0,B_s+B_t−b)≥q. Equality with M is not a counterexample."
  }
]
