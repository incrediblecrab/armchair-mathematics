{
  "action": "deepen",
  "reason": "The two-pin exclusions give no candidate. Break XOR symmetry by fixing seven coordinates individually and making only the other nine interchangeable. This leaves 1,280 orbit variables for a section, allows arbitrarily many off-layer orbits, and permits an exact search for the necessary Δ≥5 threshold.",
  "hypothesis": {
    "idea": "At (17,7), a counterexample may have a high-Δ section whose membership depends on the exact subset of seven distinguished points and the number of selected points in a nine-point block.",
    "why": "This symmetry does not force any distinguished point to behave like another, or force complementary members to occur together. Both antichain compatibility and missing traces can be encoded exactly without expanding the orbits.",
    "compute": "Select orbit types (A,r), of weight C(9,r), forbidding distinct selected types with A⊆B and r≤s. On a test set with distinguished part I and j block points, type (A,r) realizes a trace with distinguished part T and a specified v of those j points iff A∩I=T and v≤r≤9−j+v. Use this test to forbid shattered eight-sets and count shattered seven-set types with multiplicity C(9,j). Require 10(|G|−8008)−3h₇(G)≥5; prune pinned branches with the joint shift-order bound. For any hit, expand G and recompute Δ from its traces before solving for a compatible partner. Count a counterexample only after verifying the expanded 17-point antichain has at least 19,449 members and a missing trace on every eight-set."
  }
}
