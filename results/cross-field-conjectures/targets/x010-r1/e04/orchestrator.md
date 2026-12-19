{
  "action": "extremes",
  "reason": "Test the first correction as ρ→∞, where a strict gap could vanish in a fixed-grid screen. The balance equations give |E[v f(u)]| ≤ Lip(f)√(AB/ρ), so every limiting law has E[v|u]=0. This identifies the relevant fibers before any LP search.",
  "hypothesis": {
    "idea": "Use a polygon with four tied optimal vertical fibers, each with a vertex at only one end. Set H(u)=min{4, 4+3(u+1)/4, 4−2(u−2)} and take |u|≤5/2, −H(−u)≤v≤H(u). Directly on its linear pieces, u²+H(u)H(−u)≤17, with equality exactly at u=−2,−1,1,2.",
    "why": "Conditional centering gives E[v²|u]≤H(u)H(−u), so 17 is the exact limiting support for A+B. Centered endpoint laws on the symmetric fiber pairs attain (A,B)=(1,16) and (4,13) even at finite ρ: use global resampling at rate 1 and within-fiber resampling at rate ρ−1. The unresolved comparison is whether jointly displaced fiber partners improve on the dictionary’s vertex-leaf displacements.",
    "compute": "Set t=1/ρ. Compare the full dictionary against enlargements with sites at abscissae q+zt near all four contacts simultaneously, in support directions (1+ct,1). Compare the first nonzero coefficient of the support difference, not the common limiting value 17. If positive, specialize to rational t>0 and certify an exact primal design and a strict upper dual on the full dictionary before diagonal rescaling."
  }
}
