{
  "action": "deepen",
  "reason": "Test ordinary affine G₂ at corank six for all top lengths. The 293 zero starts needing detection through length 40 all had detectors; an exact finite reduction can decide whether that persists without assuming the depth-five cutoff.",
  "hypothesis": {
    "idea": "Every corank-six zero start in affine G₂ with positive defect above it has a positive upward reflection neighbor. Generate the entire six-rank band below a symbolic top using bounded cover templates.",
    "why": "Write w=t_λv and N(λ)=ℓ(t_λ). Since |ℓ(w)−N(λ)|≤6, a cover changes N by at most 13. Along an α-coroot line, N is symmetric about the α-wall and its slopes on either side have magnitude at least 2: each chamber slope pairs a Weyl conjugate of 2ρ with α∨. Thus a reflected cover endpoint has translation λ+jα∨ or s_αλ+jα∨ with |j|≤6. This bound is independent of the top length.",
    "compute": "Iterate those templates six times, retaining exactly length-one drops. Partition the two integer translation coordinates by the piecewise-linear cover, endpoint-equality, and reflection tests, retaining every feasible region, including walls. On each region use covers to decide x≤z, but all upward reflections to compute q(y)=|U_w(y)|−(ℓ(w)−ℓ(y)). If a region fails, extract a concrete top and start and certify the entire upward star; otherwise record the exhaustive region certificate."
  }
}
