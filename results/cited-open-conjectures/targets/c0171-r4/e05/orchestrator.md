{
  "action": "deepen",
  "reason": "The leaf-restoration gain and the core-edge deletion correction depend on the same root degrees. Bounding them together could exclude every remaining degree, rather than just Δ=21. The evidence points toward the statement being true.",
  "hypothesis": {
    "idea": "Set δ=1−1/√2 and X=Σ_tails c·a(d)/√d, where d is the tail root's total degree and c its core degree. Prove the strengthened gain budget Σ_tails g(d)+δX<1. Since c·a(d)/√d≤g(d), this gives X<1/(1+δ).",
    "why": "When restoring a one-edge tail, all c core neighbors still have degree at least two. At restored degree d′≤d, the exact leaf-addition formula therefore gives a gain of at least g(d′)+δc·a(d′)/√d′, which is at least g(d)+δc·a(d)/√d. For a longer tail the tip gains at least g(2)>(1+δ)g(3), enough for the same bound. Minimality requires the total gain to be less than one.",
    "compute": "Retain c in the deletion estimate to get S≤KD+T u²+KuX. With D<0, check floor(√z+√(z−1))u²+K(z)u/(1+δ)<z−2 in exact algebraics for 21≤z≤35. For z≥36, use A(d)=1/[2(√d+√(d−1))²]≥1/(8d), giving K(z)/z≤max_{0≤r≤1} 8r(1−r)²/(1+r²)≤11/10. Verify the last univariate inequality and, with h=√z≥6, verify 2h(1−1/h)²+11h²(1−1/h)/[10(1+δ)]<h²−2. This would give S<z−2≤b throughout the remaining range, contradicting the exact failure criterion S>b."
  }
}
