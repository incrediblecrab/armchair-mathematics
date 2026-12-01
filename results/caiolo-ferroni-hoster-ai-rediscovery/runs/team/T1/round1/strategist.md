[
  {
    "id": "H1",
    "idea": "Test rank-5 and rank-6 paving matroids with one large hyperplane and a tunable number of circuit-hyperplanes.",
    "why": "Write H*(x)=(1+x)^(r−1)G(x/(1+x)^2). Gamma-positivity excludes positive zeros, and a nonreal zero of G forces nonreal zeros of H*. In these ranks G=g0+g1 z+g2 z². The paper's nonmatroid in Remark 7.4 has (g0,g1,g2)=(4,19,23), giving discriminant −7. Merging uniform hyperplanes changes precisely the flags through coatoms, with separate controls for merger size and count.",
    "compute": "For r=5,6, r+2≤n≤24 and r≤h≤n−2, take B={0,…,h−1} in Z/n. Group the r-sets C satisfying |C∩B|≤r−2 by their sum modulo n. Choose a largest residue class c and its first t members in lexicographic order, for every feasible t. The bases are all r-sets except those inside B or among the chosen members. The exceptional hyperplanes meet pairwise in at most r−2 points, so this defines a paving matroid. Put Q(k)=F*(U_{r−1,k})−binom(k,r−1)F*(U_{r−1,r−1}). Grouping coatoms in Props. 4.6–4.7 gives H*=H*(U_{r,n})+Q(h)+tQ(r); all terms come from Prop. 6.9.",
    "progress_signal": "D(t)=g1²−4g0g2 is quadratic at most in t. Check the endpoints and the integers bracketing any interior minimum. A negative value, together with (r,n,h,c,t) and the expanded H*, certifies a counterexample. Nonnegative minima exclude the entire parameter grid, not just sampled packings."
  },
  {
    "id": "H2",
    "idea": "Take a 2-sum of projective geometries of unequal orders by gluing at a point p and then deleting p.",
    "why": "In the glued matroid P, every nonempty flat avoiding p contains a point u whose line through p supplies a third point outside the flat. Thus Theorem 6.6 has no nonempty correction terms: H*(P deleting p)=H*(P)−(1+x)H*(P/p). Even if both terms are real-rooted, their difference need not be. Varying the field order on just one side changes their relative weights.",
    "compute": "Use PG(a−1,2) and PG(b−1,2^s) in coordinate spans over GF(2^s) meeting exactly at p; keep p once to form P. Sweep 3≤a,b≤7 and 1≤s≤8. A flat of P has type (i,j,e): its component dimensions and their common indicator e for containing p; its rank is i+j−e. In a d-space over GF(q), there are Gaussian binomial [d choose k]_q subspaces of dimension k, of which [d−1 choose k−1]_q contain p if p is present, zero otherwise. Multiply the two component counts for each common indicator. Apply Props. 4.6–4.7 to this table on P and on [p,top], then subtract as above.",
    "progress_signal": "For the resulting G, form W=G/gcd(G,G'). If the Sturm variation difference V(−∞)−V(+∞) for W is less than deg W, return (a,b,s), the expanded H*, and those exact variations. Equality throughout rules out this field-order mismatch on the tested grid."
  },
  {
    "id": "H3",
    "idea": "Test the 3-connected cographic matroids of K_{3,m}, with or without one extra edge between two of the three hubs.",
    "why": "Each right-vertex star is a three-element circuit in the cographic matroid, while each hub star is a long circuit meeting every one of those small circuits. This tests dependencies across several ranks without a 2-sum separation. The rank grows as 2m−2 plus the extra-edge indicator, so a quadratic discriminant or coefficient log-concavity alone no longer suffices.",
    "compute": "Use 4≤m≤10 and extra-edge indicator ε=0,1. A cographic flat is F=E minus B where B is a bridgeless spanning subgraph, allowing isolated vertices; rk(F)=|F|+1−components(B). Encode B by the extra-edge bit and the counts of right vertices with neighborhoods ∅, AB, AC, BC, ABC, where A,B,C denote the hubs. A singleton neighborhood would give a bridge; check one representative of each remaining type for bridges. Subflats correspond to bridgeless supersets of the edge set B. Count them by distributing vertices of each neighborhood type among its supersets with multinomial weights, retaining any extra edge already present. Feed these multiplicities and ranks to Props. 4.6–4.7.",
    "progress_signal": "For square-free W=G/gcd(G,G'), compute the Hermite matrix (s_{i+j}) for 0≤i,j<deg W from the Newton sums of its roots. A negative principal minor, reported with its indices, exact value, (m,ε), and expanded H*, certifies nonreal roots. Positive definiteness throughout certifies real-rootedness for this graph range and is evidence for, not a proof of, the conjecture."
  }
]
