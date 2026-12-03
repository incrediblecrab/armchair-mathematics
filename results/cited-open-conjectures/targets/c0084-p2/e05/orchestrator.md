{
  "action": "deepen",
  "reason": "Test affine A₃ at arbitrary length. The length-16 near miss shows that two required descents can eliminate positive neighbors; the remaining question is whether an outside neighbor must always survive. Affine rank order gives an exact search without a length cutoff.",
  "hypothesis": {
    "idea": "Prioritize J={s₁,s₃}, where the near miss occurs, then test the adjacent pair {s₁,s₂}. Search for a zero-defect start with positivity above it but no eligible positive neighbor, without restricting reflection labels or length gaps.",
    "why": "For a window u, put B_a(u;i,r)=floor((u_a−r)/4)+[a≤i], with i,r,a in {1,2,3,4}. Its affine rank at (i,r+4h) is Σ_a max(0,B_a−h). Thus u≤w exactly when, for every i,r and m=1,…,4, the sum of the m largest B entries for u is at most that for w. This removes the unbounded rank threshold h.",
    "compute": "For each a<b, the right reflection replaces (u_a,u_b) by (u_b+4k,u_a−4k). Bound every m-entry subset sum of the reflected B by the top's m-largest sum. Each constraint has slope 0 or ±1 in k, so the admissible integers form one interval, possibly empty. Summing its cardinality over the six pairs gives the full degree. Use these bounds in a Presburger search for x≤z≤w with q_w(x)=0<q_w(z), requiring q_w(y)=0 for every upward reflected y≤w retaining J. Independently verify any model by reduced subwords and list every eligible neighbor with its degree; report an exclusion only for branches proved unsatisfiable."
  }
}
