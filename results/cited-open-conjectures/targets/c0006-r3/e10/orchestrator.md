{
  "action": "deepen",
  "reason": "Two exceptional vertices are the first repair that can escape the C₅ word model. One exceptional vertex has red neighbours in at most two blue-adjacent core types, so a C₅ type can reproduce all its red edges. Two red-adjacent exceptions can instead split a shared neighbour type between them. The previous relocation tests did not allow this.",
  "hypothesis": {
    "idea": "At k=3, ℓ=2t+1, delete two vertices from W=(AB)^t E^t (DC)^t and insert two exceptional vertices x,y at arbitrary positions. Keep the surviving core unchanged, but allow xy to be red and choose all edges from x,y to the core afresh.",
    "why": "For example, x can see D and part of E in red, while y sees B and the rest of E in red. They then behave partly like A and C, but xy can be red rather than the forced blue AC edge. Their disjoint red neighbourhoods prevent a red triangle through xy.",
    "compute": "Search t=4 through 16 at the exact target N=5t. Discard deletion pairs whose core still has a blue AP_{2t+1}. Encode both insertion positions and both red neighbourhoods: each neighbourhood must lie in a blue core clique, and the two must be disjoint when xy is red. Add a blocking clause for each blue AP_{2t+1} found. For any survivor, output the ordered colouring, enumerate all red triangles, and certify maximum left-start blue AP length at most 2t by the interval recurrence."
  }
}
