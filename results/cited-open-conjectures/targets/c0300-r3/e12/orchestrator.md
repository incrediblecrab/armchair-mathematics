{
  "action": "deepen",
  "reason": "Two tight cores can force a fractional obstruction even when their union is not tight: a coloring must use maximum independent sets on both cores and induce the same joint distribution on their shared vertices. The earlier edge-join tests did not check this compatibility on shared paths or cycles.",
  "hypothesis": {
    "idea": "Two enumerated tight cores of order at most 32 have incompatible trace distributions on a common induced path or cycle of 4–8 vertices, despite their union being planar and subcubic.",
    "why": "At marginal 3/8, each core attains its maximum independent-set size in expectation, so every sampled set restricts to a maximum set on each core. Equality of the full trace laws is also sufficient: sample a common trace, then independently sample each side conditional on that trace. This makes compatibility an exact test, not a proxy.",
    "compute": "Enumerate overlap identifications up to symmetry and retain finite simple, triangle-free, subcubic planar unions. For each, solve a rational feasibility LP on the two lists of maximum sets: require vertex marginals 3/8 on each side and equal probability for every overlap trace. For any infeasible case, output the union's edge list and recover nonnegative integer weights w; verify 8 max_I w(I) < 3 sum_v w(v) by exact maximum-weight independent-set computation before claiming a counterexample."
  }
}
