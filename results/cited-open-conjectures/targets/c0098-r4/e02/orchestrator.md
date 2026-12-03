{
  "action": "deepen",
  "reason": "At p=17 the earlier filter leaves asymmetric noncaps unresolved. Tracking how many points lie on each line parallel to the maximal line gives a stronger bound before any point-by-point search.",
  "hypothesis": {
    "idea": "Every surviving p=17 pattern either exceeds the direction budget at the level of parallel-line occupancies or has no exact realization.",
    "why": "Write the maximal line as the x-axis with coordinate set A of size r. In plane i, write the points at transverse coordinate c≠0 as (b,c v_i) with b in B_i(c). Their chords to A give slopes (B_i(c)−A)/c, so Cauchy–Davenport gives |B_i(c)|≤k_i−r+1. For a fixed pair of planes i,j, chords between occupied levels c and qc project onto the ray spanned by qv_j−v_i and determine at least |B_i(c)|+|B_j(qc)|−1 directions. Different q give distinct rays, so their costs add for this pair.",
    "compute": "Enumerate normalized quotient rays and occupancy profiles for p=17 under 1+Σk_i+e≤17. For each plane pair and each q, take the maximum chord bound over compatible occupied levels c. Sum these maxima over rays outside the occupied planes and reject if the sum exceeds e; on a ray belonging to plane k reject if its bound exceeds k_k. Do not sum exterior costs across different plane pairs. For survivors, enumerate A up to affine equivalence and the actual fibers, pruning by exact direction counts. For any witness return all 17 points, a nonzero affine-frame determinant, and the complete secant-direction list normalized at the first nonzero coordinate; otherwise report whether exhaustion was complete."
  }
}
