{
  "action": "deepen",
  "reason": "The evidence favors the conjectured χ_f(G) ≤ 8/3. Orders 15 and 16 are the next cutoff: if every component passes the simultaneous port test, parity raises the minimum number of degree-three vertices in a counterexample from 16 to 18.",
  "hypothesis": {
    "idea": "Every connected triangle-free subcubic planar graph H on 15 or 16 vertices admits an independent-set law with vertex marginals 3/8 and intersection probability in [1/8, 1/4] for every nonadjacent pair of ports.",
    "why": "A failed law is not itself a counterexample. But if an infeasible subset of its pair constraints can be imposed by actual paths, it gives a candidate without requiring every pair constraint to be realizable.",
    "compute": "Enumerate H up to isomorphism, trying eight-set certificates first and exact rational LP on misses. For each infeasible LP, extract a minimal infeasible set of pair bounds. Add a length-two path for each lower bound and a length-three path for each upper bound. If the result is not simple, planar, triangle-free and subcubic, branch by dropping each core bound in turn to search for another infeasible core. For any legal result, output its edges and nonnegative integer vertex weights of total W, and compute the exact maximum independent-set weight A. Only 8A < 3W certifies a counterexample."
  }
}
