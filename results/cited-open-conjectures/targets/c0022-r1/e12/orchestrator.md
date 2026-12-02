{
  "action": "deepen",
  "reason": "The systematic cover search tested twofold covers. The 990-vertex example tested one threefold cover, not the general case. A sharp bound makes the remaining cover degrees cheap to exhaust over the existing quotient catalogue.",
  "hypothesis": {
    "idea": "Test antipodal covers of degree r≥3 over realized distance-regular quotients, starting at diameter 11, the first possible failure in this class.",
    "why": "Write an interior distance as d−j, with 2≤j<d/2. Antipodal folding gives u_{d−j}=−u_j/(r−1), with u_j>0 at θ₁. Beating d therefore requires r j(2d−j)<d²(1−u_j)<d². In particular r<d²/[4(d−1)], so only r=3 needs testing at diameters 11–14.",
    "compute": "For each catalogued quotient of diameter m, reconstruct the folded-array candidates. At d=2m require r to divide the quotient's c_m and set the cover's c_m to c_m(quotient)/r. At d=2m+1 enumerate positive t=c_{m+1} with b_m=(r−1)t≤a_m(quotient). Isolate θ₁ exactly and test the same j against both endpoints: (d−j)²r>d²(r−1+u_j) and (d−j)²(r−1+u₁)>(d−1)²(r−1+u_j). Check multiplicities and intersection numbers before seeking an explicit cover; report a counterexample only after verifying its distance layers."
  }
}
