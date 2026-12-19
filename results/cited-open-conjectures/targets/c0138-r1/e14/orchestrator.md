{
  "action": "deepen",
  "reason": "The evidence favors the bound, but does not prove it. One exact search can settle degree 9 for every q ≤ 4096 without a height or radicand cutoff: the earlier search covered D < 2q, leaving only D ≥ 2q.",
  "hypothesis": {
    "idea": "No degree-9 witness has 2 ≤ q ≤ 4096 and D = |p⁹ − kq⁹| ≥ 2q.",
    "why": "A witness requires D³p³k < q¹⁵, p > q and k > p⁹/(2q⁹). Thus D < q⁴ and D³p¹² < 2q²⁴. Since D ≥ 2q, this gives 4p¹² < q²¹. Because D < q⁴ ≤ q⁵/2, the absolute least residue of p⁹ modulo q⁵ must equal D.",
    "compute": "For each q, enumerate q < p with 4p¹² < q²¹ in coprime residue classes p = u + nq modulo q. Within each class, (u+nq)⁹ modulo q⁵ is a polynomial of degree at most four in n, so four forward differences suffice to scan it exactly. Keep absolute least residues in [2q,q⁴), reconstruct k as the nearest integer to p⁹/q⁹, and recompute D in full. Test gcd(p,k)=1 and min(p⁹,kq⁹)² > (Dpkq)³. For any hit, certify irrationality and convergence; otherwise report the survivor counts and the resulting all-height exclusion."
  }
}
