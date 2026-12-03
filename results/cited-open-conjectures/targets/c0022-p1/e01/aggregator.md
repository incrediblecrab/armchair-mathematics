[
  {
    "idea": "Search parity-doubled binary cyclotomic Cayley graphs first. For odd n>1, set m=ord_n(2), let H have order n in F_(2^m)^*, and join (x,b) to (x+h,1−b) for h in H.",
    "why": "This is the strongest lead: n=23 gives a distance-regular graph where d−1 strictly beats d. The prime-order, prime-index, cyclic-code, and trace-sign proposals all search the same construction.",
    "compute": "Use the cells {0} and the multiplicative cosets of H on each parity. For one representative x per cell, tally the destination cells of x+h. BFS from (0,0); retain d≥5 only if backward and forward neighbor totals c_i,b_i are constant on every shell. Translation makes this an exact distance-regularity test. Set θ=max_{a≠0}|Σ_{h∈H}(−1)^Tr(ah)|, u_0=1, u_1=θ/n, and b_i u_{i+1}=θu_i−c_i u_{i−1}. Search small extension degrees first; n=47 is a concrete larger test with 178481 nonzero cosets.",
    "progress_signal": "At n=23, the eligible scores R_i=i²(1−u_1)/(1−u_i), in order i=4,5,6,7, are 77/8, 1925/141, 63/4, 343/23. This is not a counterexample. For any search below, a certificate is a passing parameter, its shell counts and θ, and one d/2<i≤d−2 with i²(1−u_j)−j²(1−u_i)>0 for both j=d−1 and j=d. A tie does not count."
  },
  {
    "idea": "Screen binary Hamming graphs with edges of weights 1 and t, for 2≤t<n.",
    "why": "This is the cheapest broad search: each parameter needs only n+1 weight states, and changing t can change both the distance shells and the second eigenspace.",
    "compute": "From weight h to weight l use T(h,l)=Σ_{w∈{1,t}} C(h,(h+w−l)/2)C(n−h,(w+l−h)/2), with invalid binomials zero. Group weights by BFS depth and require constant row sums into every depth. For a survivor set K_j(a)=[z^j](1−z)^a(1+z)^(n−a) and choose any a≥1 maximizing n−2a+K_t(a). On shell L_i, u_i=Σ_{h∈L_i}K_h(a)/Σ_{h∈L_i}C(n,h). After the regularity test, this works even for tied eigenvalues because each distance matrix is a polynomial in adjacency.",
    "progress_signal": "Skip even t≥4 with 3t≤2n: a weight-t edge lies in a triangle but a weight-1 edge does not, contradicting distance-regularity. The folded-cube control t=n has R_i=ni/(n+1−i), strictly increasing. For the remaining parameters the two certificate comparisons are rational."
  },
  {
    "idea": "Search bipartite doubles of single Johnson relations: on two copies of the m-subsets of [n], n>2m, join opposite signs at Johnson distance t, 1≤t≤m.",
    "why": "This includes the fixed-cross-angle construction and the n=2m+1 distance-t proposals. Only 2(m+1) states are needed, but the winning eigenspace can change when doubling introduces both signs of each eigenvalue.",
    "compute": "Index states by sign and Johnson distance j from the root subset. A t-step reaches index h with count T_t(j,h)=Σ_{j+a−b=h} C(m−j,a)C(j,t−a)C(j,b)C(n−m−j,t−b), with invalid binomials zero. Flip sign, run BFS, and reject disconnected graphs, d<5, or unequal row sums into a depth. Vertex transitivity makes this test sufficient. For survivors use the second-largest eigenvalue of the shell matrix and its right eigenvector normalized by u_0=1.",
    "progress_signal": "Exclude the doubled Odd branch n=2m+1, t=m exactly: d=2m+1 and R_i=(d−1)i²/(di−(i mod 2))≤i, whereas R_d=d²/(d+1)>d−1. Search other relations rather than retesting this branch."
  },
  {
    "idea": "Reuse the Johnson computation for the distinct mixed-angle branch: disjoint subsets across signs and Johnson distance s=m(n−2m)/n within signs.",
    "why": "Only integral s adds new graphs; otherwise this duplicates the preceding disjointness search. Integrality forces n to divide 2m², so each m has a finite, inexpensive parameter list.",
    "compute": "Enumerate divisors n>2m of 2m². Use T_m between signs and T_s within signs, then apply the same BFS, distance-regularity, and normalized shell-eigenvector tests. Include within-sign transitions when computing the diagonal shell counts.",
    "progress_signal": "The series n=2a², m=a(a−1) gives s=a−1. Its a=2 Gosset graph has diameter three and screens out; a≥3 supplies explicit further parameters without assuming distance-regularity."
  },
  {
    "idea": "Search non-incidence cross-relations between the m- and (m+1)-subspaces of F_q^(2m+1): join opposite ranks when their intersection has dimension m−r, 1≤r≤m.",
    "why": "These are distance-(2r+1) relations of the doubled Grassmann graph. Its split-generator realization is not a separate family. The search needs only 2m+2 states, though the counts are larger than for subsets.",
    "compute": "Write [j]=(q^j−1)/(q−1). Form the incidence shell matrix L with c_j=[ceil(j/2)], b_j=[m+1]−c_j and zero diagonal. Set v_0=1, v_1=x, and c_{j+1}v_{j+1}=xv_j−b_{j−1}v_{j−1}. Use v_{2r+1}(L) as the transition matrix; BFS and test constant row sums into each new depth. Linear symmetry and duality make the test sufficient. For survivors, isolate the second-largest root of the shell characteristic polynomial and compare scores in its exact real algebraic field.",
    "progress_signal": "Use r=0 only as a control. There d=2m+1, θ=√q[m], and, writing S_i=(1−u_i)/(1−u_1), one has S_{2j}=(([m+1]+θ)/([m+1]−1))Σ_{h=0}^{j−1}q^(−h) and S_{2j+1}=1+S_{2j}/√q. The scores increase within each eligible parity, and S_d/S_{d−1}<(d+1)/d, so d wins strictly."
  },
  {
    "idea": "Close the folded Johnson family J(2m,m) modulo complementation symbolically rather than scanning m≥10.",
    "why": "Folding changes the second eigenspace, but the quotient still has a strictly increasing score.",
    "compute": "Only even Johnson levels descend, giving k=m² and θ_1=(m−2)²−2. The cosine recurrence gives 1−u_i=2(2m−1)i(m−i)/(m²(m−1)); invariance under i↔m−i makes the formula valid on quotient shells.",
    "progress_signal": "R_i=(m−1)i/(m−i) strictly increases through d=floor(m/2). No parameter is a counterexample."
  },
  {
    "idea": "Keep ordinary Hamming and even-dimensional unitary dual polar graphs as closed-form controls, not search targets.",
    "why": "Both have an exact monotonicity certificate for every parameter, independent of diameter.",
    "compute": "For H(d,q), a mean-zero one-coordinate eigenfunction gives 1−u_i=qi/(d(q−1)), hence R_i=i. For the unitary graph on maximal isotropic subspaces in dimension 2d over F_(s²), put Q=s². Its intersection recurrence gives (1−u_i)/(1−u_1)=Σ_{h=0}^{i−1}Q^(−h).",
    "progress_signal": "The unitary sum divided by i is a decreasing average, so its score strictly increases, as does the Hamming score. Both families have unique maximizer d."
  },
  {
    "idea": "Apply the diameter cutoff before any spectral work; it disposes of every strongly regular proposal, including Paley graphs.",
    "why": "For d≤4 there is no integer d/2<i≤d−2. Equation (2) already restricts the maximum to the claimed endpoints.",
    "compute": "A connected noncomplete strongly regular graph has d=2, and a complete graph has d=1. Neither needs a cosine computation.",
    "progress_signal": "Reject every such parameter outright. The first possible strict interior witness is i=3 at d=5."
  }
]
