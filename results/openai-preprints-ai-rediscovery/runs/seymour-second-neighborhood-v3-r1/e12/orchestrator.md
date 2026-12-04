{
  "action": "synth",
  "direction": "P",
  "reason": "Combine pair replacement with the freedom to prescribe the old gap vector. A failed repair at unit gaps tests only one choice of weights; minimum strict order requires failure for every positive gap vector and every merged weight.",
  "hypothesis": {
    "idea": "In a minimum-order strict graph, some ordered pair (s,d) with no arc s→d admits a repair with outgoing set O=Fₛ after reweighting by w=Bg, g>0. This O stays profitable for every g: deleting the pair preserves its direct targets and can only shrink its cover.",
    "why": "Fix merged weight t>0. A seed has bᵢ≤0. A predecessor of a forced incoming vertex is itself forced exactly when it cannot remain outside, namely bᵢ≤t. Thus repair fails iff a simple directed path, possibly of length zero, ends at a seed, has bᵢ≤t throughout, and starts at k with k∈O or bₖ+t≤cₖ. This tests the entire forced closure, not just the first blocker.",
    "compute": "Prove the fixed-t path criterion in Lean. For fixed g, each path ending at a seed forbids the closed interval [max_path bᵢ, cₖ−bₖ], with upper endpoint +∞ if k∈O. Normalize ∑gᵢ=1. The endpoint comparisons are linear in g, so use exact rational inequalities to test whether blocking intervals can cover all t>0 for every g and every eligible pair, enforcing MB=I. An uncovered point must have strictly positive g and t."
  }
}
