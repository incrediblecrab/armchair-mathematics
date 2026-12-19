{
  "action": "extremes",
  "reason": "Test the large-k interior, where the degree grows proportionally to k. The endpoint results do not control this regime, and one negative limiting value would give a way to find an explicit finite counterexample.",
  "hypothesis": {
    "idea": "Search for a negative leading term of [t^d]C along rays d/k=h+x, with h integral and 0<x<1. Start with (6,4,2) → (4,3,3,2), then vary the three row gaps: take λ=(a+b+c,b+c,c) and μ=(a+b+c−2,b+c−1,c+1,2), with a,c≥1 and b≥2. This changes the hook factors while keeping the prefix differences fixed at (2,3,2).",
    "why": "Write A(q,t)=[P_μ(t)]J_λ(q,t)=(1−t)^v B(q,t), removing the maximal common power, and set m=|λ|−v. For m>0 and rational x, take k through multiples of its denominator. Exact binomial extraction shows that (m−1)! [t^((h+x)k)]C/k^(m−1) tends to F_h(x)=Σ_{i≤h}([q^i]B(q,1))(h+x−i)^(m−1). Thus only the first nonzero Taylor coefficient of A at t=1 is needed to screen every open chamber.",
    "compute": "Compute that Taylor coefficient by dominance-interval triangular conversion. Test each F_h for negativity on (0,1) by exact polynomial sign isolation. If negative, choose a rational witness x and double denominator-compatible k until the exact coefficient is negative; verify that specific (λ,μ,k,d) by independent Hall–Littlewood basis elimination. If F_h vanishes identically in an occupied chamber, inspect the next power of k rather than treating zero as evidence of positivity."
  }
}
