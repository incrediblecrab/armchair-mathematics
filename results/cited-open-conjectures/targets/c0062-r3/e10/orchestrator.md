{
  "action": "synth",
  "reason": "The evidence favors positivity, but the rectangle scan tests only the case where all three parts of the conjugate source are equal. A single three-variable calculation per target can test every width-three source of the same size, without a new constant term for each pair.",
  "hypothesis": {
    "idea": "Test every unreduced pair with λ=(3^a,2^c,1^e). Strict dominance at the first row forces μ=(2^b,1^(n−2b)), so the dual calculation always starts from the same two-row q-Whittaker family.",
    "why": "In three variables, the lowest power of x₃ in P_ν(x;t,q) is ν₃, and its coefficient is exactly P_(ν₁,ν₂)(x₁,x₂;t,q), by determinant shift and stability. Thus the x₃^a coefficient of one residual determines all coordinates with ν₃=a, including every nonrectangular source at that layer.",
    "compute": "Start with R=P_(n−b,b)(x;t,0), keeping q indeterminate. For a=0,1,…,⌊n/3⌋, expand [x₃^a]R in the two-variable monic P(t,q) basis. For each coordinate h indexed by (u,v), subtract h·P_(u,v,a)(x;t,q) from R using interlacing branching; check that the entire layer vanishes. For λ=(u,v,a)′, dual Cauchy gives F(q,t)=h·c_λ(q,t). Start at n=14 and apply the existing all-k lattice test to each unreduced pair, checking rectangle overlaps against the constant-term results. If a Newton difference is negative, evaluate the actual A(k,d); verify any negative coefficient independently by Pieri inversion."
  }
}
