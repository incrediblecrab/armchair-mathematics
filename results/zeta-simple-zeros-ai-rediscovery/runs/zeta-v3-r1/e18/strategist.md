[
  {
    "idea": "Count crossings of a nonzero level of Hardy’s Z-function, then charge the crossings that cannot be continued to level zero to stationary points.",
    "why": "On a compact interval let R_y count regular interior crossings of level y>0, and let C count interior points with Z′=0 and 0≤Z≤y, including stationary inflections. Then R_0 ≥ R_y−2C−2. Split at every stationary point and follow each y-crossing down its monotone interval. It either reaches a simple zero or ends at a point counted by C or at a boundary. Each stationary point can be charged at most twice. This needs neither a lower bound on |Z′| at zeros nor a limit as y tends to zero.",
    "compute": "Prove the charging inequality in Lean first for a finite list of monotone intervals. Then test y=1/4 on dyadic height blocks using interval arithmetic: certify a lower bound for R_y and an upper bound for C, rather than counting only the stationary points a numerical solver finds.",
    "progress_signal": "A certified positive value of R_y−2C−2 gives an unconditional simple-zero count on that block. The asymptotic target is a surplus proportional to T log T on every sufficiently large dyadic block."
  },
  {
    "idea": "Replace the single length cutoff in the Möbius mollifier by separate caps on the number of primes selected from disjoint prime blocks.",
    "why": "The shifted diagonal then factors exactly, even before taking a limit. For a prime block P with cap K, its factor is the sum of coefficients of X^i Y^j for i,j≤K in ∏_{p∈P}(1−X p^(−1−β)−Y p^(−1−α)+XY/p). The XY coefficient is independent of both shifts: when p divides both indices, the gcd factor cancels the shifts. This gives access to the shifted diagonal itself, not just its unshifted minimum.",
    "compute": "Prove the coefficient identity by induction over the primes and compare it with direct divisor-pair enumeration for P={2,3,5,7}, K=2. For a scalable test, take block j with primes in (T^(2^(−j−1)/16), T^(2^(−j)/16)] and cap j+2. Every mollifier index is at most T^(3/8), since Σ_{j≥0}(j+2)2^(−j)=6.",
    "progress_signal": "A truncated polynomial multiplication computes each block using only (K+1)^2 coefficients. Enclosing the shifted values and mixed derivatives lets one test whether these shorter supports retain a numerical moment margin before attempting an off-diagonal proof. The diagonal identity alone does not establish density."
  },
  {
    "idea": "Reduce positive density to a comparison of exponentially smoothed counts and a doubling bound, without requiring a sharp asymptotic for N(T).",
    "why": "Let L_S(T) and L_N(T) weight the respective positive ordinates by 2^(−γ/T), with the original multiplicities. For every integer k≥1, L_S(T/k) ≤ S(T)+2^(1−k)L_N(T): below T each weight is at most one, and above T the extra decay is at least the stated factor. Also N(T)≤2L_N(T). These inequalities avoid applying a Tauberian theorem to the signed count S−κN.",
    "compute": "Prove both inequalities for finite weighted multisets, then pass to summable series by truncation. As an exact Lean test, assume eventually L_S(T)≥L_N(T)/10 and L_N(T)≤3L_N(T/2). Iterate doubling four times and use k=16; the resulting coefficient of N(T) is (1/810−1/32768)/2.",
    "progress_signal": "The rational coefficient exceeds 1/2000, giving a concrete conditional density theorem. More generally, for any smoothed proportion p>0 and fixed doubling constant D, choose m with pD^(−m)>2^(1−2^m). The remaining analytic obligations are precisely the smoothed numerator comparison and denominator doubling; neither is assumed as an unconditional result."
  }
]
