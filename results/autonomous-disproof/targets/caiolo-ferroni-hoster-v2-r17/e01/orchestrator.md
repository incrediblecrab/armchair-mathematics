{
  "action": "swarm",
  "reason": "Start with an exact rank-five test and a higher-rank search in parallel. Rank five is the first rank where a reciprocal dual Chow polynomial can fail real-rootedness through a negative quadratic discriminant; structured families also allow tests well beyond the ranks where enumerating flats is practical.",
  "hypothesis": {
    "idea": "Search rank-five truncations of direct sums of uniform matroids with very unequal summand sizes. Independently test sparse paving matroids, graphic matroids with large cliques joined along small separators, and higher-rank versions of the truncation family.",
    "why": "Unequal summands let the numbers of flats and chains at different ranks grow at different rates. Truncation preserves the lower flats but changes their intervals to the top, giving a concrete way to vary the middle coefficient relative to the outer coefficients.",
    "compute": "For d=rk(t)-rk(s), compute K_st=(-1)^d sum_{s<=u<=t} mu(s,u)x^(rk(u)-rk(s)). Set H_tt=1 and H_st=sum_{s<u<=t}(K_su/(x-1))H_ut. Group equivalent flats with exact multiplicities. In rank five, write H=a(1+x^4)+b(x+x^3)+cx^2: all zeros are nonpositive real exactly when both roots of a y^2+b y+c-2a lie in (-infinity,-2], since y=x+1/x. Test this with integer arithmetic; use exact Sturm counts with multiplicities in higher ranks. For any failure, retain the explicit matroid parameters and independently recompute the polynomial from its flat intervals."
  }
}
