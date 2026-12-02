[
  {
    "idea": "Look for a rank 3–5 minor with consecutive rows but two gaps in its column indices.",
    "why": "Consecutive rows lose no generality if arbitrary columns are allowed: in the Schur-alternant formula, expanding the product of the row and column Schur polynomials by the Littlewood–Richardson rule expresses any minor as a nonnegative integer sum of minors with rows starting at 0 and consecutive. Thus a negative coefficient anywhere must survive in at least one such minor. Testing only consecutive columns misses this reduction's main candidates.",
    "compute": "Set f_n(q)=P_{n+1,1}(q,1)=prod_{h=1}^n(hq+n+1-h). For r=3,4,5 take I=(0,...,r-1) and every r-element J from {0,...,12} with at least two successive differences greater than 1. Compute F(q)=det[f_{i+j}(q)] by cached polynomial Laplace expansion. With D=sum(I)+sum(J), scan coefficients through floor(D/2); the rest follow by symmetry.",
    "progress_signal": "Report I,J,k and the signed integer [q^k]F. By homogeneity this is exactly the original coefficient of a^k b^(D-k), not merely a value at a specialization."
  },
  {
    "idea": "Test the first six mixed coefficients of high-rank, far-shifted consecutive minors near a=0.",
    "why": "At q=0 the entries are factorials. Already at rank two and shift s, the determinant is only 1/(s+2) of its diagonal product. Large shifts therefore give substantial cancellation at a boundary where the constant coefficient is known positive but its neighboring coefficients are not settled by numerical moment positivity.",
    "compute": "Use I=(0,...,r-1), J=(s,...,s+r-1), s in {12,48,96}, and r=8,...,20. Form f_n(q) modulo q^7 and eliminate over Q[q]/(q^7), reusing one elimination per shift for all leading sizes. Every pivot is invertible: the rank-r constant determinant is prod_{j=0}^{r-1} j!(s+j)!. Read off degrees 1 through 6 exactly.",
    "progress_signal": "Check the factorial constant before trusting the mixed coefficients. A negative entry at degree k certifies the monomial a^k b^(r(s+r-1)-k); an all-nonnegative run excludes both six-coefficient tails by symmetry."
  },
  {
    "idea": "Target the middle coefficient at odd shifts and ranks congruent to 2 modulo 4, where a negative term in the symmetric-basis expansion can contribute.",
    "why": "Write S=a+b and p=ab. The rank-2, shift-1 minor is 2S^4+4S^2p-p^2: the negative term reaches only the middle monomial, whose coefficient is still 19. The same sign mechanism persists at higher candidate ranks: at (a,b)=(-1,1) odd moments vanish, so the odd-shift determinant is minus a square after grouping indices by parity. Since its degree D is divisible by 4, this value is exactly the coefficient of p^(D/2) in the symmetric basis.",
    "compute": "Take I=(0,...,r-1), J=(s,...,s+r-1), r in {6,10,14}, s in {1,3,7}, and D=r(s+r-1). Pair factors h and n+1-h in (8.4) to write P_{n+1,1}=S^n g_n(p/S^2). Recover gamma_j=[u^j]det[g_{s+i+j'}(u)]_{0<=i,j'<r} by exact integer evaluation and interpolation through degree D/2. For k=D/2,D/2-1,D/2-2 compute sum_{j=0}^k gamma_j binom(D-2j,k-j).",
    "progress_signal": "The binomial sum, not a negative gamma_j, is the certificate if it is negative. Positive sums rule out the proposed central coefficients for those ranks and shifts without claiming the conjecture is proved."
  }
]
