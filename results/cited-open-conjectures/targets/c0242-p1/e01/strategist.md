[
  {
    "idea": "Test whether the square-row bisection at N = 4t²−3 can occur in two overlapping windows of a deficit-four profile on n = N+3. Start with t = 46,…,64; the first untested size is n = 8464.",
    "why": "Write S_h = Σ_{i=0}^N (−1)^i binom(N,i) F(h+i). Deficit at least four is equivalent to S_0=S_1=S_2=S_3=0: these are all four order-N forward differences, up to sign. The second paper supplies an exact bisection identity on four adjacent positions beginning at x = 2t²−t−3. The question is whether such exceptions are compatible across shifts.",
    "compute": "For h=0,1 impose F(h+i)=F(h+N−i) for 0≤i<N/2 except i=x,…,x+3. Leave the exceptional bits unrestricted, and impose no reflection assumptions on windows 2 and 3. The two full sets of reflection edges form a path on 0,…,N+1; deleting eight edges and including the last two free bits leaves at most 11 binary components. Sum each window's signed binomial coefficients by component, then test all ≤2048 assignments with integers.",
    "progress_signal": "A nonconstant assignment with three zero window sums identifies the remaining obstruction exactly. Four zeros certify a counterexample: report t, the component bits, and (S_0,S_1,S_2,S_3)."
  },
  {
    "idea": "Look for a counterexample supported on exactly five weights: s, s±a, s±b at even n=2s, with 0<a<b≤s.",
    "why": "Reflection kills the odd centered moments. Writing C_j=binom(2s,s+j), the other two vanish exactly when a is odd, b is even, C_0−2C_a+2C_b=0, and a²C_a=b²C_b. Together these determine b² from a, so no search over pairs of offsets is needed.",
    "compute": "Scan even 8194≤n≤32768, skipping sizes with a prime in [n−2,n+1] by the paper's prime bound. Generate C_a by the adjacent-binomial recurrence. For odd a while 2C_a>C_0, test whether 2a²C_a/(2C_a−C_0) is an integer square with even root a<b≤s. Only then compute C_b and check both equations exactly.",
    "progress_signal": "An admissible square is a candidate, not a certificate. Report (n,a,b) and the two exact zero residuals for a hit. No hit excludes every five-weight profile of this shape in the scanned range, extending the paper's negative evidence through 8192 only for this family."
  },
  {
    "idea": "Search dense periodic profiles with no imposed grid reflection: modulo p=97 or 353, let F select any union of the 32 multiplicative cosets of the subgroup H of index 32.",
    "why": "Periodicity supplies an arithmetic cancellation different from mirror pairing. In Z[z]/(z^p−1), every coefficient of (1−z)^p is divisible by p, so every order-N window sum has the factor p^floor(N/p). This does not imply zero, but it motivates testing periodic words; the cosets leave 32 independent bits searchable by meet-in-the-middle.",
    "compute": "For 8193≤n≤8320 set N=n−3 and fix F(0)=0 by complementation. Compute B=(1−z)^N modulo z^p−1 and 1000000007. For each coset C form the four-vector with entry h equal to Σ_{r: (r+h) mod p ∈ C} B_r for h=0,…,3. Split the cosets 16+16 and match opposite modular subset sums, retaining all matching masks. Discard the empty mask and recompute every survivor's four window sums over the integers.",
    "progress_signal": "A nonempty modular match merits exact checking; divisibility alone is not evidence of a counterexample. A hit is specified by n, p, the selected coset representatives, and four integer zeros. No nonempty modular match already excludes that entire family at that size."
  }
]
