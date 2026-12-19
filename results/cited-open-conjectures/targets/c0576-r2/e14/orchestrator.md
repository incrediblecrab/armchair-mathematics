{
  "action": "synth",
  "reason": "No counterexample is certified. The three unresolved height-8 branches share the same nef cone, so a zero-volume candidate in one branch can exclude an entire face from all three.",
  "hypothesis": {
    "idea": "Every nef profile with negative Euler score in the remaining Fano-dual branches lies on a zero-volume face.",
    "why": "Let X be nef with V(X)=0 and Y lie in its minimal nef face. Then X−εY is nef for sufficiently small ε>0. Mixed degrees of nef classes are nonnegative by successive flag expansions, so expanding X=(X−εY)+εY gives 0=V(X)≥ε⁴V(Y). Thus the whole face has zero volume.",
    "compute": "Search (h,c)=(5,2),(6,2),(6,3) jointly at a=8 with Q≤−1, the interval tests, and the 952 pencil cuts. At each nef zero-volume hit X, take primitive integral normals u_i spanning the active facet normals of the full nef cone at X, oriented nonnegative on the cone. Add Σ_i u_i(D)≥1 to all three branches: it excludes the face of X but no integral big nef class. For any survivor with V>0, retain the explicit heights and rational interval witnesses and independently recompute the inverse-bundle Euler score by LLPP. Exhaustion would settle only these branches, not the conjecture."
  }
}
