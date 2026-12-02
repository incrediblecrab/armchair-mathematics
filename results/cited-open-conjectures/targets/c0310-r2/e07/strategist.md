[
  {
    "idea": "Look for a negative shoulder coefficient in rank four, masking the endpoints and midpoint so they cannot conceal it.",
    "why": "For a permutation term in the determinant, write n_i=i+σ(i) with the actual row and column indices paired. After normalization at t=1, its coefficient distribution has mean D/2 regardless of the pairing, but variance ∑ n_i(n_i+2)/(6(n_i+1)) depends on the pairing. Odd permutation terms could therefore outweigh even ones away from the midpoint.",
    "compute": "Set C_n(t)=∏_{h=1}^n(h+(n+1-h)t). Fix I=(0,1,4,10) and enumerate four-element J⊆{0,…,40} with sum 69 or 89, giving D=84 or 104. Use w(k)=k(D-k)(2k-D)^2. For each permutation product Q(t), compute (w(t d/dt)Q)(1) from its first four derivatives. Sum separately over even and odd permutations to get E and O. Expand the full determinants for the 24 smallest E/O at each degree, prioritizing any E<O.",
    "progress_signal": "E-O=∑_k w(k)c_k, with w nonnegative and zero at 0, D/2 and D. Thus E<O guarantees a negative ordinary coefficient strictly away from those positions. Report its exact integer value and I,J,k; E≥O alone excludes nothing."
  },
  {
    "idea": "Test whether the checkerboard sign of a high-rank adjugate breaks in a low degree when different interior indices are deleted from the rows and columns.",
    "why": "Deleting a column from a matrix with consecutive rows does not test these off-diagonal cofactors. One adjugate gives every pair of deletions at once, so ranks 27 and 35 are accessible without computing hundreds of full polynomial determinants.",
    "compute": "For N=28,36 put L=(2N-2)! and H_ij=C_{i+j}(Lt)/(i!j!) for 0≤i,j<N. Compute adj(H)=det(H)H^{-1} modulo t^11. This uses integer series: H(0)_ij=binom(i+j,i) is the product of the unit lower Pascal matrix and its transpose, hence has determinant one. For each 1≤u<v≤N-2, inspect degrees 1 through 10 of (-1)^(u+v)adj(H)_{v,u}.",
    "progress_signal": "A negative entry coefficient is already the sign of a full minor coefficient, not a summand. For the certificate take I={0,…,N-1} minus u and J={0,…,N-1} minus v; multiply the degree-k coefficient by (∏_{i∈I}i!)(∏_{j∈J}j!)/L^k to recover the exact integer."
  },
  {
    "idea": "Test mixed-step arithmetic grids at the first rank where two distinct cells contain the same moment.",
    "why": "For coprime steps p<q, equality pi+qj=pi′+qj′ first becomes possible in a square grid at rank q+1, through the displacement (q,-p). At that rank a permutation product can contain a squared moment that was impossible one rank earlier. This tests repeated whole moments rather than shared linear factors.",
    "compute": "Let T_r(s)=det[C_{s+pi+qj}(t)]_{0≤i,j<r}. For (p,q)=(2,5),(3,7),(4,7) and s=0,9, compute ranks q,q+1,q+2. Cache the exact polynomial recurrence T_{r+1}(s)=(T_r(s)T_r(s+p+q)-T_r(s+p)T_r(s+q))/T_{r-1}(s+p+q), starting with T_0=1 and T_1(s)=C_s. Inspect the quotient coefficients through half of D=rs+(p+q)r(r-1)/2; symmetry supplies the rest.",
    "progress_signal": "A negative quotient coefficient gives the certificate I=(0,p,…,(r-1)p), J=(s,s+q,…,s+(r-1)q), k and its exact value. If all are nonnegative, the collision threshold is excluded for these parameters; that strengthens the existing evidence favoring the conjecture without proving it."
  }
]
