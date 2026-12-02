{
  "action": "deepen",
  "reason": "The evidence favors the conjecture. One regime still lacks a deep exact test at large n: above the Tracy–Widom window but below the linear right tail. Rigorous integer bounds can test it without computing complete rows.",
  "hypothesis": {
    "idea": "Test whether q can increase under L in this intermediate regime. An increase would identify a site to follow, not itself refute the conjecture.",
    "why": "For the RSK shape λ, let S count permutations having λ_i−i=k−1 for some i. This counts every permutation with LIS k exactly once. An excess permutation must have λ₂≥k+1, so Greene’s theorem gives two increasing subsequences whose union contains m=2k+2 positions. The induced permutation on those positions avoids 321. Thus S−E≤P_{n,k}≤S, where E=binom(n,m)^2 (n−m)! Catalan(m), or zero if m>n. This error bound can be much smaller than the margin being tested.",
    "compute": "Compute S by the fixed-n discrete Bessel occupancy sum S=Σ_{j=k}^n (−1)^(j−k) binom(n,j)^2 (n−j)! binom(2j−1,j−k); cross-check it against direct RSK enumeration for small n. For n=4096 and 16384, test windows centered at floor(4√n), floor(6√n), and floor(n^(3/4)). Pad each window by 16 sites and propagate the integer intervals [max(0,S−E),S] through 16 applications of L, trimming one site per side each time. Track q′/q by interval cross-multiplication. Recompute any candidate failure from exact LIS counts and report it only with its preceding triple A,B,C and negative integer B²−AC; an interval straddling zero is inconclusive."
  }
}
