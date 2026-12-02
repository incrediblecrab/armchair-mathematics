[
  {
    "idea": "Test the first x-layer where the P₀ pivot introduces a subtraction: [x^r] of a minor with I=(0,…,r−1) and J=(0,m+1,…,m+r−1).",
    "why": "Removing the P₀=1 pivot replaces each remaining entry by P_{i+j}−P_iP_j. The product cannot affect the lowest layer x^(r−1), but it competes with the two-component contribution in the very next layer. The shifted lowest-layer tests did not see this subtraction.",
    "compute": "Take r=8,10 and m=8,20,32. At a=1,b=t put c_n=[x]P_n and e_n=[x²]P_n. On the nonzero row and column indices form C_ij=c_{i+j}, E_ij=e_{i+j}, u_i=c_i, v_j=c_j. The target layer is exactly F(t)=tr(adj(C)E)−vᵀadj(C)u. Compute the two terms by integer determinants and interpolate at t=0,…,d, where d=sum(I)+sum(J)−r.",
    "progress_signal": "Look for a p where the coefficient of the rank-one term exceeds that of the trace term. Recompute [x^r a^(d−p)b^p] of the original determinant from (8.1). If there is no such p, the entire x^r layer is excluded for each tested pair."
  },
  {
    "idea": "Test whether signed corrections to the leading Gaussian term turn negative at large rank, three or four x-degrees below the maximum.",
    "why": "For the leading order-r determinant H_r, the top x^D term, D=r(r−1)/2, uses only c₂=a+b. At x^(D−q), higher cumulants enter with determinant signs. Holding q fixed makes it possible to test every shape split at ranks well beyond the full-coefficient search.",
    "compute": "Use r=18,24,32 and q=3,4. Set c_n=[x]P_n( x;1,t). For 0≤i,j<r form B_ij=i!j![u^i v^j] exp(sum_{l,m≥1} c_{l+m}u^l v^m z^(l+m−2)/(l!m!)), modulo z^(2q+1). By (8.3), removing the separate u-only and v-only factors is a unit-triangular basis change, so [z^(2q)]det B=[x^(D−q)]H_r. Each contributing term has D−q cumulant factors, at most 2q of order above two. Divide out (1+t)^(D−3q); the quotient has degree at most 4q, so t=0,…,4q suffices.",
    "progress_signal": "Multiply the common factor back before testing signs: a negative quotient coefficient alone is not a witness. A negative restored coefficient [t^p] gives the exact target [x^(D−q)a^(D+q−p)b^p] for direct verification."
  },
  {
    "idea": "Look for a negative residue-class sum of b-coefficients in a middle x-layer of a minor with step-two columns.",
    "why": "At a=1,b=−1, (8.1) gives P_{n+2}=(x²−n²)P_n. Thus columns two apart have aligned factors at the signed specialization. A fourth-root-of-unity filter tests whether this cancellation makes one class of b-exponents negative in aggregate, without mistaking a signed evaluation for a counterexample.",
    "compute": "Use r=8,10, I=(0,…,r−1), J=(s,s+2,…,s+2r−2), s=9,17. Compute F_k(z)=[x^k]det[P_{i+j}(x;1,z)] for z=1,−1,i,−i by exact integer or Gaussian-integer interpolation in x through degree S=sum(I)+sum(J). For k in the middle third of [r,sum(J)] and h=0,1,2,3, compute (F_k(1)+(−1)^h F_k(−1)+2 Re(i^(−h)F_k(i)))/4.",
    "progress_signal": "A negative sum guarantees a negative coefficient with b-exponent p congruent to h modulo 4. For that minor and k, interpolate F_k(t) from (8.1) and report p and the negative integer [x^k a^(S−k−p)b^p]. Nonnegative sums rule out only this aggregate signal, not individual negative coefficients."
  }
]
