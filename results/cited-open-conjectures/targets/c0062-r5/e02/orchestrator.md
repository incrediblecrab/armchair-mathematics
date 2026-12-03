{
  "action": "deepen",
  "reason": "The searches so far cover selected families, not every target of every small source. An exact census can test interior coefficients and targets without guessing which shapes produce the strongest cancellation.",
  "hypothesis": {
    "idea": "A first failure may occur for a modest-size source with several distinct parts and a target that is neither near-column nor three-row. Search all dominated pairs in increasing size, starting with n≤12 and k=2,3,4, then extend toward n=16.",
    "why": "One vertical Pieri recurrence computes every target for a source at once. For λ, set r=ℓ(λ) and remove its first column to obtain α. In e_r P_α the dominance-largest term is P_λ with coefficient 1: the only way to remove a vertical r-strip from λ is to remove one cell from every row. Thus all other same-size terms are already known when processing partitions in increasing dominance order.",
    "compute": "Write T_{λμ}=[P_μ(t)]P_λ(t^k,t), starting with T_{∅∅}=1. Compute e_r P_α in the Hall–Littlewood basis from row T_α using Hall–Littlewood Pieri, then subtract T_ν times the Macdonald vertical Pieri coefficient for every ν≠λ in e_r P_α(t^k,t). Multiply the resulting row by ∏_{u∈λ}[k·arm(u)+leg(u)+1]_t before checking signs. Start with exact series through degree 128; count a row as fully tested only after exact polynomial division or a proven degree bound. Independently verify any hit by Macdonald branching and Hall–Littlewood coefficient extraction, reporting λ, μ, k, d and the exact negative coefficient."
  }
}
