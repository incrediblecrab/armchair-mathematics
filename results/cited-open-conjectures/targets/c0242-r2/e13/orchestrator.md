{
  "action": "deepen",
  "reason": "At n=8197, the four difference windows force the first seven reflected differences into just three cases up to complementation. This makes an unrestricted search practical to start without assuming symmetry or sparsity. Both pure reflection classes have already been excluded at this size.",
  "hypothesis": {
    "idea": "Test whether any mixed-reflection profile at n=8197 cancels all four moments. First solve the two even moments for d_k=F(k)−F(8197−k); only then complete surviving trit vectors to Boolean profiles.",
    "why": "Deficit ≥4 implies (T−1)^8194 F(t)=0 for t=0,…,3. Modulo 8191 this gives Δ³h=0 for h_i=F(8191+i)−F(i), i=0,…,6, exactly since |Δ³h|≤8. Thus Δ²h=c is constant, and 9c=h_0−2h_3+h_6 has magnitude at most 4. Hence h is affine and, being ternary on seven sites, constant. If h=±1, the seven initial d's are all equal to ±1. If h=0, reduction of the same windows modulo 2 gives period two for F(i+1)−F(i) modulo 2. Consequently (d_0,…,d_6)=(a,0,−a,0,a,0,−a), a∈{−1,0,1}.",
    "compute": "Up to complementation, start with the zero prefix, the all-one prefix, and (1,0,−1,0,1,0,−1). At each prime 4098<p≤8197, put r=8197−p and enforce Σ_{k≤r}(−1)^k C(r,k)d_k(1,k(r−k))=(0,0) modulo p. Process cuts in increasing r, matching half-gap sums at wide gaps. Check both even moments over the integers on every surviving tail. For each mixed survivor, nonzero d_k fixes its Boolean pair; at zero d_k choose 00 or 11 and solve centered rows 1 and 3 exactly. Report a counterexample only with its explicit profile and four exact zero moments; an exhaustive miss excludes only n=8197."
  }
}
