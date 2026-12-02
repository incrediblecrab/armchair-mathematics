{
  "action": "deepen",
  "reason": "Lowering the five-leaf top cannot add any upward maximal neighbor of the fixed start x. There are only eight to check, and the length-18 witness z can remain after the sole length-19 detector is excluded.",
  "hypothesis": {
    "idea": "Some J-maximal top u in [z,w] excludes the endpoint of root 011101 while preserving zero defect at x and positive defect at z.",
    "why": "For h=ℓ(w)−ℓ(u), let L_v count reflections t with tv≤w but tv≰u. Then q_u(v)=q_w(v)+h−L_v. Thus x stays neutral exactly when L_x=h, and z stays positive exactly when L_z≤h. The same identity detects old neutral neighbors that become positive.",
    "compute": "Enumerate all such tops u, starting with coatoms. Require L_x=h, L_z≤h, and L_v=h for every retained one of the seven originally neutral maximal neighbors. Also test tops retaining the old detector y: it becomes neutral exactly when L_y=h+1. For any hit, report u as a reduced word and independently recount unrestricted degrees at x, z, and every retained maximal neighbor."
  }
}
