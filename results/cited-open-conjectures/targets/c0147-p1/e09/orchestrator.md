{
  "action": "deepen",
  "reason": "The evidence favors positivity. A single coefficient bound could exclude all sufficiently large k for every fixed pair, without testing the t-layers separately.",
  "hypothesis": {
    "idea": "For each λ≤μ, compute an explicit K(μ,λ) beyond which no counterexample is possible. Write F=[s_λ]J_μ and G=(F(q,t)−F(1,t))/(q−1).",
    "why": "At q=1, F(1,t)=M∏_c(1−t^{leg(c)+1}), where M=[s_λ]∏_j e_{μ′_j}>0. After normalization this gives a symmetric unimodal main term M∏_c[k(leg(c)+1)]. In the central degree range its coefficients grow at least as k^{n−1}, while the correction −G(q,q^k)/(1−q)^{n−1} is uniformly O(k^{n−2}).",
    "compute": "Let B=Σ_c(leg(c)+1) and D=kB+Σ_c arm(c)−n. For B>2, choose K so that for every k≥K, floor(D/2)≤kB−n−(k−1) and M binom(k+n−2,n−1)>||G||₁ binom(floor(D/2)+n−2,n−2). The left side is the main coefficient at d=k−1 and, by unimodality and symmetry, a lower bound through floor(D/2); the right side bounds the absolute correction there. Below k use F(q,0), whose Schur coefficient is a conjugate Kostka–Foulkes polynomial; above the midpoint use reciprocity. Handle B≤2 directly and compute an explicit cutoff for (11,9,4) → (3⁸), distinguishing the certified tail from the unresolved finite range."
  }
}
