[
  {
    "idea": "Look just above the peak of P_m P_n for unequal sizes: 18 ≤ n ≤ 50 and 3 ≤ m < n.",
    "why": "Moving from (m,n) to (m−1,n+1) increases the total number of permutation pairs by a factor of (n+1)/m. But the typical LIS length scales roughly as 2√n, so making the sizes more unequal can shift the summed LIS downward. Just above the peak, that shift works against the increase in total count.",
    "compute": "Build all rows through size 51 by the Young-lattice recurrence f(∅)=1, f(λ)=Σ f(λ minus one removable corner). By RSK, P_{s,j}=Σ_{λ⊢s, λ₁=j} f(λ)². For each pair compute A_d=[x^d]P_{m−1}P_{n+1} and B_d=[x^d]P_mP_n at every degree; rank the first six degrees above the mode of B by the exact ratio A_d/B_d.",
    "progress_signal": "A triple (m,n,d) with the two integers A_d < B_d is a certificate. If none occurs, the full scan excludes every degree for the stated unequal-size pairs, not just the upper shoulder."
  },
  {
    "idea": "On the diagonal m=n, test even degrees d=2k for 4 ≤ k ≤ 7 and 18 ≤ n ≤ 200.",
    "why": "The balanced split k+k can contribute negatively: for example, P_{3,3}P_{5,3}−P_{4,3}²=1·61−9²=−20. For fixed k this split eventually dominates the convolution because j(2k−j) is largest at j=k and fixed-LIS column j has exponential growth rate j². The target is a crossover where the balanced split carries enough weight while its contribution is still negative.",
    "compute": "Use Gessel's determinants through order 13 and series degree 402. Compute modulo primes greater than 402 with product greater than 201!; after multiplying each series coefficient by (s!)², reconstruct the integer u_j(s), then difference adjacent columns. For each (n,k), sum P_{n−1,j}P_{n+1,2k−j}−P_{n,j}P_{n,2k−j} over 1 ≤ j < 2k.",
    "progress_signal": "Record the balanced term and the sum of all remaining terms separately. Only a negative total certifies (n,n,2k); otherwise the exact offset shows whether the balanced deficit ever comes close to a violation."
  },
  {
    "idea": "Test degrees a fixed distance t below the top when the shorter factor cannot realize every tail shape: 2 ≤ t ≤ 16, 3 ≤ m ≤ 2t, and arbitrary n ≥ m.",
    "why": "Writing a shape as (s−r,μ) with μ⊢r, the constraint μ₁ ≤ s−r can exclude shapes on the short side but disappears for s ≥ 2r. This targets a support boundary and allows an exact test for unbounded n.",
    "compute": "Set b_r(s)=P_{s,s−r}, zero outside the support. Compute it by summing squared hook-length dimensions over the valid shapes (s−r,μ). At degree m+n−t the difference is D(n)=Σ_{r=0}^t (b_r(m−1)b_{t−r}(n+1)−b_r(m)b_{t−r}(n)). Check m ≤ n < 2t directly. For n ≥ 2t, each long-side tableau dimension is a polynomial in its size of degree at most t, so D has degree at most 2t. Interpolate exactly at n=2t,…,4t and isolate real roots to test the sign on integer arguments.",
    "progress_signal": "Evaluate any candidate negative integer argument again by the hook-length sum and report (m,n,m+n−t,D(n)). If no negative interval contains an integer, the entire stated family is excluded, with no cutoff on n."
  }
]
