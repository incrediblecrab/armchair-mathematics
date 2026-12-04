{
  "action": "deepen",
  "reason": "The one-arc refit tests miss a feature of missing-pair cycles: two consecutive insertions create the same second neighbor in the same row. Test whole cycles and consecutive runs before trying to combine individual determinant signs.",
  "direction": "P",
  "hypothesis": {
    "idea": "At the maximum-arc extremum, first treat a cycle of vertex-disjoint missing pairs (u_i,v_i) with K_i={v_{i+1}} and L_i={u_{i-1}} for insertion u_i→v_i, indices cyclic. Seek a nonempty batch of these insertions whose matrix remains strict after refitting.",
    "why": "For a selected index set H, the gain at (u_i,v_i) is c_i when i∈H. The loss at (u_i,v_{i+1}) is exactly one when i∈H or i+1∈H, even when both hold. Disjoint endpoints rule out paths using two new arcs. Thus a full cycle of length m pays m losses rather than the 2m counted by adding singleton updates. A strict refit for any batch contradicts arc maximality.",
    "compute": "Prove the batch identity in Lean first. For consecutive runs and the full cycle, write the update as N=M+UAVᵀ, with U,V selecting tails and heads. Under extremality each batch needs a nonzero y≥0 with yᵀN≤0; multiply by the same B=M⁻¹≥0 to couple those inequalities across runs. Test whether they are jointly contradictory, keeping relaxed matrix examples distinct from genuine graph examples. Do not extend the identity to overlapping endpoints without accounting for paths using two new arcs."
  }
}
