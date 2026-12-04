{
  "action": "deepen",
  "direction": "P",
  "reason": "Target the triangle-rich K₄-free case by using common neighbors to suppress edges during vertex sampling. The first test is a quantitative bound for graphs with large minimum edge codegree; it does not assume that every triangle-rich graph has this property.",
  "hypothesis": {
    "idea": "For a D-regular graph, give x one vector block for each z∈N(x): the normalized centered indicator of N(x)∩N(z) inside N(z), scaled by 1/√D. For adjacent x,y and a shared root z, their indicator supports are disjoint by K₄-freeness. Thus every shared block contributes negatively. If every edge has codegree at least t>0, the resulting unit vectors satisfy ⟨v_x,v_y⟩≤−(t/D)² on every edge.",
    "why": "Keep vertices lying on the positive side of k independent random hyperplanes. Each vertex survives with probability 2⁻ᵏ, but an edge of correlation −δ survives with probability (1/4−arcsin(δ)/(2π))ᵏ. With k=⌊log₂(D)/2⌋, this should give the desired independence bound whenever (t/D)² log D exceeds a sufficiently large multiple of log log D.",
    "compute": "First prove the explicit bound α≥n/[2ᵏ+D(1−2 arcsin((t/D)²)/π)ᵏ] by applying the independence bound to the sampled graph and Cauchy–Schwarz to its expectations. Then retain the actual correlation of each edge instead of the minimum: determine which codegree distributions leave too many surviving edges, and whether their surviving triangles are sparse enough for the logged triangle-deletion bound."
  }
}
