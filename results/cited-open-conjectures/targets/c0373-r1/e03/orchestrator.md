{
  "action": "deepen",
  "reason": "Every row through n=400 is certified at all orders. The shrinking shoulder margins suggest a more discriminating test than extending that cutoff: look for an iteration order at which the limiting LIS density loses log-concavity.",
  "hypothesis": {
    "idea": "Some iterate of the differential operator T(f)=(f')²−ff'' is negative for the Tracy–Widom GUE density f=F₂'. Its location would identify an order r and a narrow window k≈2√n+s n^(1/6) to test exactly.",
    "why": "On the scaled LIS grid with spacing h=n^(−1/6), the discrete operator on a smooth profile satisfies L_h f=h²T(f)+O(h⁴). A negative limiting iterate is a search lead, not a certificate for any finite n.",
    "compute": "Set c₀=−(log f)'' and iterate c_{j+1}=2c_j−(log c_j)'' while c_j>0. A first negative c_j targets order r=j+1. Use high-precision Taylor derivatives from Painlevé II, scan −12≤s≤12 through order 24, and recheck candidate signs at doubled precision. For a surviving candidate, test increasing n>400 by reconstructing only P_{n,k−r},…,P_{n,k+r} from exact Gessel counts at nearby grid indices. Report a counterexample only with explicit n,k,r and the exact preceding triple (u,v,w) satisfying v²<uw."
  }
}
