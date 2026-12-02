[
  {
    "idea": "Test the shoulders of the LIS-sum distribution when the long permutation's integer mode changes but the short permutation's mode does not.",
    "why": "For nearly equal indices, the factorial advantage of the outer product is only (n+1)/m. A mode change identifies degrees where moving one letter might reduce the probability mass enough to erase that advantage; the mode change itself is not evidence of failure.",
    "compute": "From Bornemann's exact table, let k_s be the smallest mode of row s. Select 261 ≤ n ≤ 999 with k_n ≠ k_{n+1}, and m in {n−1,n−3} with k_{m−1}=k_m. Test every d within 2 ceil(n^(1/6)) of k_m+k_n. Compute both full integer convolution coefficients A(m−1) and A(m), including splits outside the modal window.",
    "progress_signal": "Let B=A(m)/(m!n!) and B'=A(m−1)/((m−1)!(n+1)!). Report the largest exact fraction (n+1)(B−B')/((n−m+1)B). It exceeds 1 exactly when D<0; otherwise it measures how much of the available margin the mode change consumed."
  },
  {
    "idea": "On the diagonal m=n=s, test s<d<3s/2, where the marked-subsequence model predicts negative curvature at the central LIS split but the uniform deficit certificate does not apply.",
    "why": "The number of permutations with a marked increasing k-subsequence is b(s,k)=binom(s,k)^2(s−k)!. Its exact ratio b(s−1,k)b(s+1,k)/b(s,k)^2 is below 1 when (2s+1)k>s(s+1). Thus k near d/2 is on the negative side. The question is whether compensation from the other splits survives replacing marked counts by exact LIS counts.",
    "compute": "For s in {300,450,600,900}, test every integer s<d<3s/2. From the exact table compute A0=[x^d]P_s² and A1=[x^d]P_{s−1}P_{s+1}. Compute C0,C1 by the same convolutions with b in place of p. Compare the full-product ratios A1/A0 and C1/C0 by integer cross-multiplication, separately for even and odd d.",
    "progress_signal": "Report the minimum of A1/A0 for each size and parity, alongside C1/C0 at that same degree. This distinguishes a loss of margin caused by counting exact LIS lengths from a negative split already present in the marked model. Only A1−A0<0 certifies failure."
  },
  {
    "idea": "Far beyond the tabulated indices, test where the two contributions with short-side deficits 0 and 1 exchange order. Take m=r=t², d=n, for t in {12,16,20}.",
    "why": "In A(m) those contributions are exactly a_{n,r} and (m−1)²a_{n,r−1}. The marked-subsequence estimate for their crossover is n*=(m−1)t+r−1. At that scale, shortening the short side changes the weight of the one-deficit contribution from (m−1)² to (m−2)². This tests a specific competition with a support endpoint, not positivity of Newton coefficients.",
    "compute": "For each t and every integer |n−n*|≤2t, compute the two weights from the log's stable formula [z^k]F_n; n≥2r−1 throughout. At each adjacent sign change of their difference, and at the n minimizing their relative gap, compute D=sum_{h=0}^r (a_{m−1,h}a_{n+1,r−h}−a_{m,h}a_{n,r−h}) exactly. Use tabulated short rows and the stable formula only on the long side.",
    "progress_signal": "Report the signed subtotal for h=0,1 and the signed remainder for h≥2 at the same triple. Their sum is the certificate: a negative subtotal alone is not. Positive full sums at the crossover would add evidence for the conjecture in this skewed family without ruling out other parameters."
  }
]
