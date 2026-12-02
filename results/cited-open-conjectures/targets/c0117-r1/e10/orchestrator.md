{
  "action": "deepen",
  "reason": "The evidence favors the conjecture. The exact scan ends at n=256, but a single exact row can certify an infinite tail. This could settle degrees 8–10 and replace the exponential cutoff T_m with a polynomial one.",
  "hypothesis": {
    "idea": "For m≥2 and r=d−1≥2, let u_j(n) count permutations with LIS at most j, taking u_j(n)=0 for j≤0. Then D(m,n,d)≥L(n), where L(n)=(r−1)u_r(n)−(r−1)u_{r−1}(n)−Σ_{k=2}^m P_{m,k}u_{d−k}(n).",
    "why": "Keep only the k=1 term of the positive product. At least r maximum-insertion slots preserve an LIS of length r, so P_{n+1,r}−P_{n,r}≥(r−1)P_{n,r}. Every subtracted moment in L grows by a factor at most (r−1)² per step, whereas u_r has nondecreasing growth ratios. Thus L(N)>0 and u_r(N+1)≥(r−1)²u_r(N) certify D>0 for every n≥N.",
    "compute": "First test d=8,9,10 and 13≤m≤2d−2, the only unresolved smaller indices for those degrees. Find an exact anchor N for each pair and convolve any gap from 257 to N−1. For a uniform cutoff, use Schur–Weyl duality and Cauchy–Schwarz to get u_r(n)≥r^{2n}/binom(n+r²−1,r²−1), while u_{r−1}(n)≤(r−1)^{2n}. Derive an explicit O(m³ log(m+1)) cutoff throughout the remaining range d<3m−4. A negative L is inconclusive; only a negative exact D counts."
  }
}
