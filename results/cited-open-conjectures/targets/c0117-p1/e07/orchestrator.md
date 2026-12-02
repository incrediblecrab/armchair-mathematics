{
  "action": "deepen",
  "reason": "The insertion identity gives a finite cutoff in n for each fixed m, independent of degree or deficit. It already proves m=3 for every n≥3 and can turn the existing sweep into all-n certificates for further small m.",
  "hypothesis": {
    "idea": "Condition on a single long permutation with LIS length l. If u slots increase its LIS, its contribution to the target is x^l times ((n+1−u+ux)P_{m−1}−P_m). Since 1≤u≤n and every coefficient is affine in u, it suffices that both (n+x)P_{m−1} and (1+nx)P_{m−1} dominate P_m coefficientwise.",
    "why": "For m≥2, both endpoint inequalities eventually hold: each coefficient with positive slope grows with n, and the zero-slope boundary coefficients already agree or dominate. For m=3, substituting P₂=x+x² and P₃=x+4x²+x³ gives cutoff n=3 exactly. This argument does not require the disproved lower bound on J.",
    "compute": "For m=3 through 10, compute the least endpoint cutoff N(m) exactly from the short rows. Certify all n≥N(m), then close the finite gaps above 260 in increasing order of m. To reduce that work, at degree d test each split k+l=d using the sharper endpoints u=1 and u=n−l+1: an increasing subsequence of length l cannot end before position l. Compute the full exact convolution only at degrees this screen leaves undecided. Report the largest fully certified range of m; only a negative full coefficient is a counterexample."
  }
}
