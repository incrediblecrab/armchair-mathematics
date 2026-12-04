{
  "action": "deepen",
  "reason": "The binary rank certificate is sufficient but not necessary. A fractional certificate can prove the same unrestricted bound without finding a matrix, and its feasibility can be checked in exact arithmetic.",
  "hypothesis": {
    "idea": "Put D=Z_n∖B. Seek rotation-invariant rational weights q(u)≥0 on binary n-vectors, with q(0)=1, such that for every pattern v on D, the weights of vectors restricting to v sum to 1. Rotation invariance gives the same property on every D+t.",
    "why": "For any nonzero x supported in D+t, uniform projection gives Σ_u q(u)(−1)^(u·x)=0; for x=0 the sum is 2^|D|. In a valid hole family A, each pair H,K has H∪K⊆D+t for some t, so H△K is supported there too. Summing over pairs gives Σ_u q(u)(Σ_{H∈A}(−1)^(u·H))²=2^|D|·|A|. The u=0 term alone is |A|², proving the bound.",
    "compute": "Start with n=17 and |D|=8,9. Use one variable per rotation orbit of u and one equation per pattern on D; each coefficient counts orbit members with that restriction. Discard nonzero orbits containing a vector that vanishes on D, since q(0)=1 already fills the zero-pattern equation. Retain exact rational witnesses. Prioritize any proven infeasible case for unrestricted weighted-mask clique search: LP infeasibility alone is not a counterexample."
  }
}
