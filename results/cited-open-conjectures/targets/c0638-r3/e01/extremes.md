{
  "reduction": "No counterexample found. A witness must be a pair (n,k), not a single permutation or tableau. Three adjacent positive masses are necessary, so the first structurally nontrivial size is n=3. The cited verification through 50 and Theorem 1.2 narrow any actual failure to 51 ≤ n < 10^(10^65); 51 is a lower bound, not a known failure. Lemmas 3.5 and 3.8 further require n<k^6 and either k≤64 or (k−1)^2<15n. Rank 2 is excluded: the sufficient test in the proof of Lemma 3.5 reduces to (4/3)^n ≥ 2 binom(n+3,3), which holds at 51 and whose left-to-right ratio increases thereafter. Rank n−1 is also excluded: P[n,n−1]=(n−1)^2, while both tableau dimensions contributing to P[n,n−2] are less than (n−1)^2/2. For the remaining indices put r=n−k, M_j=(n!)²/((j!)²(n−j)!), and V_j=P[n,j]/M_j. M_j counts permutations with a marked increasing j-subsequence. Failure is exactly V_{k−1}V_{k+1}/V_k² > (1+1/k)²(1+1/r). Thus the question is how much the three marking corrections bend, not how small the middle mass is.",
  "extreme_profiles": "Write C=log(P[n,k]²/(P[n,k−1]P[n,k+1])). The closest asymptotic profile is k/n → 2−√2, where the minimum interior C is asymptotic to (3+2√2)/n, on the positive side. To derive it, set W_j=Σ_{i=0}^{n−j}(−1)^i binom(2j+2i−1,i)M_{j+i}, the paper's U_{n−j}(n). For α=k/n in a compact subinterval of (0,1), expansion gives log V_k=−2r/k+r/k²−r²/k³+O(n⁻²). Indeed, after division by M_k the absolute i-th summand has leading term (2r/k)^i/i! and first relative correction −i(i−1)/(2r)−(i²+5i)/(4k). The uniform factorial tail permits summation; the surplus W_k−P[n,k] is zero or exponentially small relative to W_k by Lemmas 3.7–3.8. Consequently nC=2/α+1/(1−α)+O(1/n), uniquely minimized at α=2−√2. The other scales do not lower this minimum: for k=o(n), the supplied regional bounds in §3 give nC→∞; for r=o(n), the increasing H_j and its increment bound in Lemma 3.8 give C≥log(1+1/r)−log(1+1/k). This settles the asymptotic optimization, not the sign at every finite size.",
  "families": [
    {
      "idea": "Take n=m and k the nearest integer to (2−√2)m.",
      "why": "This realizes the smallest asymptotic relative margin. It also separates near-equality from failure: for m≥128, Lemma 3.8 already certifies strict positivity.",
      "compute": "Here 2k>n for m≥128, so Lemma 3.7 gives P[n,j]=W_j at all three indices. The exact integer certificate is W_k²−W_{k−1}W_{k+1}, using only the finite binomial sums above.",
      "progress_signal": "mC → 3+2√2. The two successive mass ratios agree to leading order, so comparing only their leading terms would miss the sign."
    },
    {
      "idea": "Take n=2m, k=m−1, m≥4: the first size at which a second row changes the central W count.",
      "why": "A surplus in W_k can conceal a deficit in the true middle mass. Its first possible shape occurs at n=2k+2 and is the rectangle (m,m).",
      "compute": "In increasing index order the exact triple is (W_{m−2}−E, W_{m−1}−Cat_m², W_m), where Cat_m=binom(2m,m)/(m+1). E is the sum of squared hook-length dimensions of exactly four shapes: (m+1,m−1), (m,m−1,1), (m−1,m−1,2), and (m−1,m−1,1,1). Square the middle entry and subtract the product of the outer two.",
      "progress_signal": "nC → 6, close to the optimum 3+2√2. The rectangle correction has the adverse sign, but is too small relative to W_{m−1} to affect the leading curvature."
    },
    {
      "idea": "Take n=15m²+1, k=15m+1, just outside the elementary upper-tail certificate.",
      "why": "Here (k−1)²=15(n−1), so the simpler test in Lemma 3.8 misses by one unit of size. Unlike the linear families, one cannot identify the exact masses with W.",
      "compute": "Use the radial Toda identity (2.47) as a formal-series recurrence: F_0=1, F_1=Σ z^s/(s!)², F_{j+1}=(F_j(F_j′+zF_j″)−z(F_j′)²)/F_{j−1}. Start F_1 through degree n+k; each step loses one degree and every divisor has constant term one. Recover the three integers as (n!)²[z^n](F_j−F_{j−1}). For modular computation, primes above n+k with product above 2(n!)² suffice to reconstruct the signed difference directly.",
      "progress_signal": "√n C → 2/√11. In (3.20)–(3.24), R_r/√n → a=(√15+√11)/2 and the contracting difference recurrence gives R_r−R_{r+1} → 1/(1−a⁻²). These give the stated coefficient; the geometrically weighted convolution changes curvature by O(1/n), and Lemma 3.10 bounds the surplus fraction by n⁻³ for sufficiently large m."
    },
    {
      "idea": "Take n=m⁶, k=2m³, exactly at the unshifted Tracy–Widom edge.",
      "why": "All three masses have the same leading coefficient, f(0)/m. Even an accurate estimate of each mass separately need not decide the inequality.",
      "compute": "Use the same exact Toda extraction at j=2m³−1, 2m³, 2m³+1. Compare the signed integer difference, not rounded density values or Poissonized probabilities.",
      "progress_signal": "m²C → κ(0)>0, with κ given by (2.19). The derivative control and fixed-size error in Lemma 3.12 justify this second-difference limit; convergence in distribution alone does not."
    }
  ]
}
