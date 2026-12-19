[
  {
    "idea": "Test the left-side crossover where removing widths below k discards about half the cumulative count. Take n=m² for m=37,38 and k=2m-d for floor(sqrt(m)) ≤ d ≤ 2 ceil(sqrt(m)).",
    "why": "The existing evidence favors the conjecture. This band tests a specific possible failure: at offsets of order sqrt(m), the saddle estimate puts log(S_k/S_{k-1}) on an order-one scale, so positive curvature of the cumulative counts S_k need not transfer to the exact masses.",
    "compute": "Set S_j=sum_{i≤j} P[n,i], h_j=(S_j-S_{j-1})/S_j, and R_k(X)=X_k²/(X_{k-1}X_{k+1}). Compute S_j=(n!)²[z^n]F_j by fast truncated-series Toda (2.47), using CRT product >1444!. Four consecutive S values give the exact factorization R_k(P)=R_k(S)R_k(h). Test every center and mark those bracketing h_j=1/2.",
    "progress_signal": "R_k(h)<1 identifies loss of curvature from subtraction; R_k(h)<1/R_k(S) gives a counterexample. Report the minimizing (n,k) and its three integer masses, not just the location of the half-count crossing."
  },
  {
    "idea": "Test where the expected number of increasing k-subsequences crosses one. For each k=54,...,64, let n₀ be the least n with binom(n,k) ≥ k!, and test n=n₀-1,n₀,n₀+1.",
    "why": "This selects widths near e sqrt(n), not the macroscopic minimum of the envelope. The first-moment tail bound changes from informative to vacuous here. That is not itself a transition in LIS; the hypothesis is that clustering of many subsequences in the same permutation erodes the exact curvature.",
    "compute": "Let E_j=binom(n,j)²(n-j)! count marked increasing j-subsequences, T_j=n!-S_{j-1} count permutations containing one, M_j=E_j/T_j be their conditional mean multiplicity, and H_j=P[n,j]/T_j. Reuse the Toda coefficients from the first test. Since P[n,j]=E_j H_j/M_j, compare R_k(M) with R_k(E)R_k(H) by integer cross-products.",
    "progress_signal": "R_k(M)>R_k(H) means multiplicity erodes the envelope curvature. Only R_k(M)>R_k(E)R_k(H) certifies failure; in that case output (n,k), the three exact P counts, and their negative gap."
  },
  {
    "idea": "Test macroscopic widths where permutations with a forced endpoint and those without one have comparable mass: 85 ≤ n ≤ 112 and floor(n/2)+2 ≤ k ≤ min(64,floor(3n/5)).",
    "why": "If w₁=1 or wₙ=n, that endpoint extends every LIS of the remaining permutation. The two endpoint classes therefore contribute shifted smaller-size counts. Mixing their union with its complement can destroy log-concavity even if both parts are log-concave; near equal weights, neither part suppresses the other.",
    "compute": "By inclusion-exclusion the endpoint union has B_j=2P[n-1,j-1]-P[n-2,j-2]; its complement has A_j=P[n,j]-B_j. Compute all terms by the finite coefficient sum (3.15): every required size s and width a satisfies s<2a+2, so U_{s-a}(s)=P[s,a] exactly. Scan every center and flag those nearest 2B_k=P[n,k].",
    "progress_signal": "With D_k(X)=X_k²-X_{k-1}X_{k+1}, isolate the mixed term C=2A_kB_k-A_{k-1}B_{k+1}-B_{k-1}A_{k+1}. A negative C shows destructive mixing; C < -D_k(A)-D_k(B) is precisely a negative gap for the unrestricted permutation counts."
  }
]
