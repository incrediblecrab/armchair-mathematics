{
  "action": "deepen",
  "reason": "A latin conjugacy class constrains fusion in the whole group, not just in the centralizer of the complementary prime part. This gives a way to exclude mixed-order twists using a proper power without assuming that a row collision for the power lifts.",
  "hypothesis": {
    "idea": "Let H=C_J(α). If C=α^J is latin, then w^J∩H={w} for every w∈Z(H), including every power of α. Thus a single g with g⁻¹wg∈H distinct from w excludes α itself.",
    "why": "Write g=dh using the unique representative d∈C of gH and h∈H. If w∈Z(H) and g⁻¹wg∈H, then w fixes gH by left multiplication. Hence wdw⁻¹ is another C-representative of gH, so it equals d. Both d and h centralize w.",
    "compute": "First target every twist with an order-p power w in the simple socle T whose Sylow p-subgroups are cyclic. For P containing w, Burnside’s normal p-complement theorem forces N_T(P)/C_T(P) to be nontrivial; verify that this p′-group acts faithfully on the order-p subgroup, giving a distinct conjugate power of w in H. Then target defining-characteristic powers in PSL_n(q), p≥5: construct a determinant-one conjugator taking an order-p unipotent w to w⁴ block by block in a Jordan basis. In both tests the certificate is fusion into H, not merely into C_J(w)."
  }
}
