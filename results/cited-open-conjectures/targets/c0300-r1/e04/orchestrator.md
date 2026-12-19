{
  "action": "deepen",
  "reason": "The two-patch tests repaired incompatible port laws by changing the local distributions. A ring tests a different condition: the port choices must close consistently around the entire cycle. Rotational symmetry makes the weighted test exact without enumerating all independent sets of the ring.",
  "hypothesis": {
    "idea": "An odd ring of identical four-port planar patches may violate the fractional bound even when two copies admit a compatible coloring.",
    "why": "If a ring violates the bound, averaging a separating weight vector over rotations preserves the strict violation. Thus only one weight per patch vertex is needed, with no assumption that the sampled independent sets repeat from patch to patch.",
    "compute": "Take connected triangle-free subcubic disk patches with four distinct degree-at-most-two ports in left and right boundary pairs. Join each right pair to the next left pair by a noncrossing matching and close the ring. Prioritize odd periods k=3,5,7,9,11 and patches with independence ratio near 3/8. Enumerate the independent sets of one patch; two states are compatible if no joining edge has both ends selected. For nonnegative patch weights w summing to one, compute A, the ring's maximum independent weight, by maximizing total state weight over closed compatible walks of exactly k steps. Use this as a separation oracle to minimize A over w. Retain only a finite simple triangle-free subcubic planar ring with an explicit edge list and integer-scaled weights of total W for which the exact closed-walk computation gives 8A<3W."
  }
}
