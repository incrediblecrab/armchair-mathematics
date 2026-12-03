{
  "action": "synth",
  "reason": "Combine the leaf-witness test with the component slack bound. At (k,n)=(3,14), this extends the matching-only filter to ℓ=4 and can reject a heavy forest before any adjacency search.",
  "hypothesis": {
    "idea": "For r=0, a three-vertex witness side at a tail leaf requires either a P vertex sending k light arcs, two isolated Q vertices, or two other Q leaves sharing a heavy head different from the original leaf’s head. The dual holds for head leaves.",
    "why": "The tail needs at least k neighbors in Q, so its three-vertex X side contains another Q. If the third vertex is P, all of S is Q and that P must send k light arcs. If both are Q, each must send to every other vertex of X∪S. Their heavy neighborhoods therefore both equal P∩S, of size at most one by acyclicity. Moreover, a P vertex sending k light arcs would give a light vertex cover of size at most 1+ℓ−k, impossible when ℓ≤2k−2. Thus each leaf lacking the required pair in that regime costs one extra unit: a component with B such leaves must satisfy m+L+B≤n−k−1.",
    "compute": "Apply the strengthened bound first to (3,14), r=0, h=12, ℓ≤4. The component orders are 8+6 or 7+7, with no isolates. In the 8+6 case the eight-vertex path has zero slack, so its opposite-polarity leaves require shared-neighbor pairs of both polarities in the six-vertex tree. That forces a double star, itself with zero slack and no second pair to support its own leaves. Check 7+7 by exact tree enumeration, then apply the filter to the remaining r=0 profiles at (3,14) and (4,14). Use cut SAT for survivors, retaining mixed three-vertex sides whenever the light-degree bound permits them. Verify any model by vertex deletions and a unique-crossing cut for every arc."
  }
}
