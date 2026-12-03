{
  "action": "team",
  "reason": "Start with an exact small-degree sweep, a targeted search on dominance covers, and a large-k test. The large-k test can detect failures beyond the parameter range of the sweep.",
  "hypothesis": {
    "idea": "Test whether a negative coefficient occurs in small degree, on a dominance cover, or in the first nonzero q-layer of an off-diagonal transition coefficient.",
    "why": "On a dominance cover there are no intermediate partitions, so basis conversion requires only one subtraction. For large k, the first nonzero q-layer can be isolated exactly after substituting q=t^k.",
    "compute": "1. Sweep all partitions through size 8 and k=2,...,8. Construct the monic Macdonald and Hall–Littlewood bases by exact Gram–Schmidt in a dominance-compatible order. Before conversion multiply the monic Macdonald function by the product of [k*a+l+1]_t over its cells, with a the arm, l the leg and [m]_t=(1-t^m)/(1-t). Use k=1 as a Schur/Kostka–Foulkes control. 2. For larger dominance covers μ<λ, compute the difference of the m_μ coefficients of the two monic functions indexed by λ, then apply the same hook multiplier. 3. For off-diagonal pairs form F(q,t)=[P_μ(t)]J_λ(q,t)/(1-t)^|λ|. If q^r is its first nonzero q-layer and [q^r t^s]F<0 in the expansion at zero, take k=s+1: no higher q-layer can contribute to degree kr+s. Recompute any hit directly at that integer k and report λ, μ, k, degree, and the exact negative coefficient."
  }
}
