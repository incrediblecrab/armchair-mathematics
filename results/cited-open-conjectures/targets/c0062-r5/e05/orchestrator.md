{
  "action": "deepen",
  "reason": "Rectangular sources admit an exact single-coefficient test that avoids computing the full basis transition. It can reach sizes beyond 16 with targets whose three or four columns all have substantial height, a regime the sparse-filling checks did not cover.",
  "hypothesis": {
    "idea": "Test λ=(r^s) against every dominated μ using a finite Macdonald constant term. Prioritize r=3, s=6,…,12 and k=2,5,8, then r=4, s=5,6 at k=2,5.",
    "why": "Macdonald duality gives C_{λμ}=H·[P_{λ′}(t,t^k)]W_{μ′}(t), where H=∏_{u∈λ}[k·arm(u)+leg(u)+1]_t. In r variables λ′=(s^r), so its monic Macdonald polynomial is just (x₁⋯xᵣ)^s. Orthogonal projection therefore needs no Macdonald polynomial construction, and the scalar-product weight is finite because its parameters are (t,t^k), in that order.",
    "compute": "Set Δ=∏_{i≠j}∏_{h=0}^{k−1}(1−t^h x_i/x_j). Compute W_{μ′}(x;t) by q-Whittaker branching, then divide H·CT[(x₁⋯xᵣ)^(−s) W_{μ′}(x;t) Δ] by CT[Δ] exactly. Cross-check the formula on the existing size≤16 census before extending it. Scan the quotient, not the signed constant-term summands; verify any negative coefficient independently by direct Pieri at the same λ,μ,k,d."
  }
}
