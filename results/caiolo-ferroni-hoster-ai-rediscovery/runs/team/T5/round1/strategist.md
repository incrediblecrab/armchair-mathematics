[
  {
    "id": "H1",
    "idea": "Test rank-5 and rank-6 paving matroids with one large hyperplane and a tunable number of circuit-hyperplanes.",
    "why": "Write H*(x)=(1+x)^(r−1)G(x/(1+x)^2). Gamma-positivity excludes positive zeros. Ranks 5 and 6 are the first where G=g0+g1·t+g2·t² can fail real-rootedness, exactly when Δ=g1²−4g0g2<0. The paper’s nonmatroid example has (g0,g1,g2)=(4,19,23) and Δ=−7. Hyperplanes of different sizes let us move these coefficients in different proportions.",
    "compute": "For r=5,6 and r+2≤n≤40, take B={0,…,h−1} in Z/n with r<h<n. Besides B, take as blocks the first m lexicographic r-sets with sum a modulo n and at most r−2 elements in B. Distinct blocks intersect in at most r−2 elements, so the r-sets contained in no block are the bases of a paving matroid. Set U_s=H*_{U(r,s)} from Proposition 6.9. Grouping Theorem 4.1 by penultimate flat gives H*=U_n−U_h−mU_r: a block of size s decreases |μ(F,E)| by binom(s−j−1,r−j−1) for each j-subset F inside it, j≤r−2. Count eligible sets by residue to bound m. Since Δ is at most quadratic in m, test the endpoints and integers adjacent to any interior vertex.",
    "progress_signal": "Parameters (r,n,h,a,m), the expanded integer H*, and Δ<0 certify a counterexample. Nonnegative minima exclude every feasible m in the search range, not just sampled packings."
  },
  {
    "id": "H2",
    "idea": "Puncture PG(r−1,q) by deleting every point of a fixed k-dimensional vector subspace W, with 1≤k<r.",
    "why": "For fixed r, the chain formula for the full geometry gives H*/q^binom(r,2) → (1+x)^(r−1) coefficientwise as q grows. All roots approach −1. Puncturing changes flag counts according to their intersections with W, giving a controlled way to test whether that multiple root splits into nonreal pairs.",
    "compute": "Every nonzero flat comes from a subspace Y not contained in W. For d=dim Y and b=dim(Y∩W), the number of rank-j subflats with intersection dimension i<j is q^((b−i)(j−i)) [b choose i]_q [d−b choose j−i]_q, using Gaussian binomials. Include the bottom flat once. Apply the lower-flat recursion of Proposition 4.6 and then Proposition 4.7 at (d,b)=(r,k). For r=5,6 compute Δ(q) symbolically and isolate its negative intervals on q≥2. For 7≤r≤14 test q=2,3,4,5,8,16,64 by Sturm counts on the square-free part of G.",
    "progress_signal": "Return an actual prime power q, the dimensions (r,k), the exact H*, and either Δ(q)<0 or a Sturm count below the square-free degree. Conversely, proving Δ(q)≥0 on [2,∞) for each k would settle this whole family in ranks 5 and 6."
  },
  {
    "id": "H3",
    "idea": "Glue the Vámos matroid V8 to a second matroid at a marked point p. Test both the parallel connection P and its 2-sum P−p.",
    "why": "The two inequivalent choices of p in V8 lie in different numbers of circuit-hyperplanes. In the deletion formula for P, deleting p couples the factors as a 2-sum, while contracting p separates them as a direct sum. These terms have no evident common interlacer; positivity of their sum does not guarantee real-rootedness.",
    "compute": "Use V8 on four disjoint pairs A,B,C,D, with only AB, AC, AD, BC, BD nonbases of size four (juxtaposition means union). For the second factor take F7, its dual, V8, or U(s,8) for 3≤s≤6; try each inequivalent pair of marked points. For X_i=X∩E_i, the rank in P is r1(X_1)+r2(X_2) minus one if both X_i span p, and unchanged otherwise. This gives at most 2^15 subsets to test for flatness. Compute H* for P and P−p by Propositions 4.6–4.7. For each polynomial form Q=H*/gcd(H*,(H*)′) and count its negative roots by Sturm.",
    "progress_signal": "Record the marked factors, whether p was deleted, the integer H*, and Sturm variations at −∞ and 0. A variation difference below deg Q certifies nonreal roots. If both matroids pass, an exact failure of common interlacing for H*_{P−p} and (1+x)H*_{P/p} would rule out that deletion-based proof strategy without being mistaken for a counterexample."
  }
]
