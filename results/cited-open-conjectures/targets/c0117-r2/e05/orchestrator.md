{
  "action": "deepen",
  "reason": "The tail certificate leaves degree 4 open for unbounded lengths. A moment-ratio test could settle entire low-degree strips with finitely many exact checks, rather than sampling more index pairs.",
  "hypothesis": {
    "idea": "For each fixed LIS width k, the column p_s=P_{s,k} has a certifiable log-convex tail. Once every width k<d reaches its threshold, each split p_{a,i}p_{m+n-a,d-i} is log-convex, hence convex, in a. Their sum is symmetric about (m+n)/2, so moving from a=m to m−1 cannot decrease it.",
    "why": "Write M_{s,k}=Σ_{i≤k}P_{s,i}, the s-th moment of |tr U|² for Haar U(k), supported on [0,k²]. Set H_s(k)=M_{s−1,k}M_{s+1,k}−M_{s,k}². This is itself a moment sequence: its integral has integrand (xy)^{s−1}(x−y)²/2. The column minor p_{s−1}p_{s+1}−p_s² equals H_s(k)+H_s(k−1)−C_s, where C_s is the integral of (xy)^{s−1}(x−y)² with x from width k and y from width k−1. Thus C_{s+1}≤k²(k−1)²C_s, whereas H_s(k) has nondecreasing successive ratios.",
    "compute": "Start at d=4 and extend through d=12 as feasible. For each 2≤k<d, find an exact t with H_t(k)>0, H_t(k)≥C_t and H_{t+1}(k)≥k²(k−1)²H_t(k); this proves column log-convexity forever after t. Width 1 is constant. For each m below the common threshold, put J=d−1, c=(J−1)² and find N≥m with L=M_{N+1,J}/M_{N,J}>c and (L−1)M_{N,J}≥(c+Σ_{j=1}^{J−1}P_{m,d−j})M_{N,J−1}. This certifies D≥0 for n≥N: the width-J contribution contains M_{n+1,J}−M_{n,J}, while all discarded negative terms are bounded by the right side at N times c^{n−N}. Check every remaining m≤n<N by exact full convolution. Report the degrees fully closed, or an explicit negative A−B; a failed sufficient bound is not a counterexample."
  }
}
