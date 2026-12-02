{
  "action": "deepen",
  "reason": "Test a two-parameter projective thinning in which the number of collapsed lines can vary at fixed point count. Every parameter pair in the proposed range is realizable, so a failed real-root test would identify an actual matroid, not just a hypothetical flag vector.",
  "hypothesis": {
    "idea": "In PG(r−1,q), retain the union of r−1 coordinate hyperplanes with common point e. Outside the union, delete m points so that exactly ℓ lines through e lose all their non-apex points. Start at rank 6, near the half-density regime, then test higher ranks.",
    "why": "Every line not through e meets the retained hyperplanes in at least two distinct points. Every plane is spanned: unless it lies in a retained hyperplane, its traces include two distinct lines, since the common intersection is only e. Thus precisely ℓ rank-2 flats disappear, each leaving one retained point, and no higher flat disappears. There are D=(q−1)^(r−2) eligible lines through e, each with q independently deletable points. For 0≤ℓ≤D, every integer m with qℓ≤m≤qℓ+(q−1)(D−ℓ) is attained.",
    "compute": "Write G_j for the gamma polynomial of PG(j−1,q). Derive and check the predicted identity Γ=G_r−mG_{r−1}−ℓtG_{r−2} by flag inclusion-exclusion: on a collapsed line the line-only and point-line corrections cancel when both ranks belong to the beta index. In rank 6, minimize the resulting quadratic discriminant over the feasible integer region, including interior stationary points; in higher ranks use exact Sturm counts. For any failure, specify the deletions line by line, recompute H* independently by kernel inversion, and certify a nonreal pair exactly."
  }
}
