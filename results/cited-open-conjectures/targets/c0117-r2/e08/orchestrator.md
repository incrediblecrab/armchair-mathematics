{
  "action": "team",
  "reason": "The branching identity suggests a test that could settle all degrees at once. After cancelling the x terms, pair the splits (i,j) and (j,i). Three local inequalities would make every paired contribution nonnegative, even when an original split is negative.",
  "hypothesis": {
    "idea": "Write p_s(k)=P_{s,k} and R_s(k)=(p_{s+1}(k)−p_s(k−1))/p_s(k) for 1≤k≤s. Test three claims in parallel: R_s(k) is nondecreasing in s; R_s(k) is nondecreasing in k; and p_s(i)p_{s+1}(i+1)≥p_s(i+1)p_{s+1}(i) for 1≤i<s.",
    "why": "Put s=m−1 and t=n. Each supported split contributes p_s(i)p_t(j)(R_t(j)−R_s(i)). For i<j≤s, length monotonicity bounds the sum with its swapped split below by (R_s(j)−R_s(i))(p_s(i)p_t(j)−p_s(j)p_t(i)). The third claim gives the second factor by chaining adjacent ratios. If j>s, the swapped split vanishes and R_t(j)≥R_t(i)≥R_s(i); diagonal splits need only length monotonicity.",
    "compute": "Test adjacent inequalities by exact integer cross-multiplication on the existing Toda rows and hook-length tail data, including k=s wherever defined. For each claim that fails, record its first failing minor and test the full coefficients at nearby lengths and degrees. A failed local inequality rejects only that proof step; report a counterexample only with explicit m,n,d and exact A<B."
  }
}
