{
  "action": "deepen",
  "reason": "The large-shape tests reached two-column targets. Three-column targets introduce new cancellations, yet an exact search beyond size 16 is still tractable: the proposed targets require at most six non-1 entries in a ternary filling.",
  "hypothesis": {
    "idea": "Test λ=(4^h,3²,2,1^h) against μ=(3^a,2^b,1^{n−3a−2b}), where n=5h+8, h=2,3,4, and a,b=1,2. Search every k for these 12 pairs.",
    "why": "Write Q_μ(t)=Σ_{ρ≤μ} d_{μρ}(t)e_{ρ′} and H_α[X;u,v]=J_α[X/(1−v);u,v]. Macdonald duality and the Hall pairing give A(q,t)=Σ_ρ d_{μρ}(t)[m_{ρ′}]H_{λ′}[X;t,q]. Since ρ′ dominates μ′, each required content has at most three letters and at most 2a+b non-1 entries. Thus the bivariate numerator can be computed without enumerating all ternary fillings.",
    "compute": "Obtain d by triangular inversion of Hall–Littlewood vertical Pieri and the required monomial coefficients by content-restricted HHL enumeration. First reproduce the logged two-column coefficients by setting a=0. Then apply the exact small-k division and large-k chamber test to each new numerator. If a Newton coefficient is negative, evaluate the chamber at admissible integers: report a counterexample only with explicit λ,μ,k,d and a negative [t^d] of the normalized quotient."
  }
}
