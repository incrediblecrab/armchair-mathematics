[
  {
    "idea": "Look for a negative coefficient in a small nonprincipal minor whose row and column lists have different gaps.",
    "why": "Lemma 8.4 rules out negative minor values at nonnegative parameters, not negative coefficients. Checking only consecutive minors can miss a failure: determinant identities that recover gapped minors involve division, which need not preserve coefficientwise positivity.",
    "compute": "Set f_n(t)=P_{n+1,1}(1,t)=prod_{h=1}^n(h+(n+1-h)t). For r=3,4, enumerate r-subsets I,J of {0,...,8} with an internal gap in each and different successive-gap lists, up to transposition. For S=sum(I)+sum(J), recover every coefficient of D(t)=det[f_{i+j}(t)] from the balanced base-B digits of D(B). One power of two B>2*r!*17^(16*r) suffices: the sum of absolute coefficients is at most r!*17^S by the permutation expansion.",
    "progress_signal": "A negative digit at position k gives the exact coefficient of a^(S-k)b^k. Report I,J,k and that integer; if all digits are nonnegative, the entire specified class is cleared."
  },
  {
    "idea": "Test the first eight mixed coefficients of consecutive minors at large Hankel shifts.",
    "why": "At t=0 the entries are factorials. For fixed i,j, the normalized entries (s+i+j)!s!/((s+i)!(s+j)!) tend to 1 as s grows. The normalized matrix thus approaches rank one, making these minors a targeted test of cancellation near the parameter axis.",
    "compute": "For r in {4,6,8} and s in {32,64,128,256}, form D(t)=det[f_{s+i+j}(t)] for 0<=i,j<r. Multiply the defining factors modulo t^9, then compute the determinant by division-free expansion over column subsets in Z[t]/(t^9). Check the constant term against prod_{j=0}^{r-1} j!(s+j)!.",
    "progress_signal": "For 1<=k<=8, a negative [t^k]D is already an exact certificate with I=(0,...,r-1), J=(s,...,s+r-1). Truncation does not approximate these coefficients."
  },
  {
    "idea": "Target the central monomial of odd-shifted minors of order 4m+2, where symmetry exposes a negative contribution specifically to that monomial.",
    "why": "Write the degree-S minor as sum_j g_j(a+b)^(S-2j)(ab)^j, with S=r(s+r-1). For odd shift s and r=4m+2, S/2 is even, so g_(S/2)=D(1,-1). Odd-indexed moments vanish there; sorting by parity gives a matrix with zero diagonal blocks and off-diagonal blocks B and B-transpose. Hence g_(S/2)=-det(B)^2. This term affects only the central monomial, but is not itself a counterexample: at r=2,s=1 it is -1 while the central coefficient is 19.",
    "compute": "Try r in {6,10,14} and s in {1,3,5}. Pair factors h and n+1-h in each entry of the shifted minor. With a+b=1 and ab=z, each pair becomes h(n+1-h)+(n+1-2h)^2*z; an unpaired middle factor is (n+1)/2. Evaluate the integer determinant at z=0,...,S/2 and interpolate to obtain the g_j exactly.",
    "progress_signal": "Compute C=sum_j g_j*binom(S-2j,S/2-j). Only C<0 certifies failure: C is exactly the coefficient of a^(S/2)b^(S/2) for the stated r,s."
  }
]
