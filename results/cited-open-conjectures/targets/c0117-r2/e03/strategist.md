[
  {
    "idea": "Look just below the first-row validity threshold: fix r in {17, 20, 24, 28, 32}, take m in {2r−1, 2r−4, floor(3r/2)}, and test d=m+n−r for every n≥2r.",
    "why": "At m=2r−1, the numerator loses a specific contribution that stable-range extrapolation would include. The putative shape (r−2,r) is invalid, but its continued two-row dimension is −Catalan(r−1). Its square therefore overstates the numerator by exactly Catalan(r−1)^2. The denominator has no corresponding correction. Smaller m tests the effect of losing several shapes at once.",
    "compute": "For fixed m,r, compute the full D by exact row convolution at n=2r,…,4r−1 and interpolate in n. These 2r values suffice: the long-row deficit-r term is b_r(n+1)−b_r(n), of degree at most 2r−1, and all other terms have degree at most 2r−2. Test the integer half-line using forward differences if nonnegative, otherwise by exact real-root isolation and checking which negative intervals contain integers.",
    "progress_signal": "A negative interval counts only if it contains an integer n; report that n and the exact D. Otherwise this rules out every gap on the tested half-lines, not just sampled gaps."
  },
  {
    "idea": "Test odd degrees deep in the lower tail: d=2k+1, 4≤k≤10, k²≤m≤3k², and n=m,m+1,m+2.",
    "why": "There is no equal-width split at odd degree. At m=n, the two orientations (k,k+1) and (k+1,k) have exactly equal denominator weights. In fixed-width asymptotics their transfer factors are a=((k+1)/k)^2 and 1/a. Their average exceeds 1 by only (a−1)^2/(2a): the first-order changes cancel. The question is whether finite-size corrections reverse this small surplus before the asymptotics settle.",
    "compute": "Use the Toda recurrence once to extract widths 1 through 20 for sizes through 303. These widths include every split for every proposed odd degree. Compute both integer convolutions A and B and minimize A/B by cross-multiplication.",
    "progress_signal": "Report the minimizing (m,n,d) and exact A/B. A/B<1 certifies failure; A/B≥1 at the minimum clears the entire specified odd-degree region."
  },
  {
    "idea": "Test highly unequal lengths n=m², 7≤m≤13, where the short row's identity permutation competes with its width-(m−1) permutations. Scan the full band m+1≤d≤n+1.",
    "why": "Writing j=d−m, the denominator's last two splits contribute P[n,j] and (m−1)^2 P[n,j+1]. The numerator has one fewer admissible split in this band. Its endpoint P[n+1,j+1] covers P[n,j] by appending the maximum, but that injection alone does not cover both denominator terms. The crossover where those terms exchange order is a specific place to test the full balance.",
    "compute": "Build exact rows through 170. Locate all sign changes of P[n,j]−(m−1)^2 P[n,j+1] by integer comparison, without assuming a unique crossover. Compute the full D at every degree in the band, including both sides of each crossover.",
    "progress_signal": "Report the exact minimum A/B and its degree relative to the nearest crossover. Only a full A<B is a counterexample; a deficit among the endpoint terms would not change the existing evidence favoring the conjecture."
  }
]
