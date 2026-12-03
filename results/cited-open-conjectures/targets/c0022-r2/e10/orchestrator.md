{
  "action": "deepen",
  "reason": "A connected two-sheeted cover can increase the diameter without changing the valency, potentially moving a Golay parent’s winning distance into the interior. All distance-regular double covers of the three near misses can be screened exhaustively, without sampling edge signings.",
  "hypothesis": {
    "idea": "Test every index-two subcode H of the three explicit parent codes C defining G23, P22, and R22. The candidate graph is the cube quotient Q_n/H, a double cover of Q_n/C.",
    "why": "Each parent is triangle-free with c₂=2, so every two-edge path lies in a unique square. In a distance-regular double cover, c₂ forces either every square to close or none to close. In the latter case the other lift of the root is at distance 4, and every neighbor of that lift is at distance 3 by traversing three sides of a square. This forces b₄=0, impossible because the parent has vertices at distance 5. If every square closes, the cover factors through the cube: coordinate flips are involutions and commute. Thus the connected covers that remain are exactly the index-two subcode quotients.",
    "compute": "Enumerate H=ker(f) for every nonzero binary linear functional f on each parent code C. For each quotient, use BFS from zero to get the diameter and check all inward, same-layer, and outward neighbor counts; translation invariance makes one root sufficient. For every distance-regular survivor, compute θ₁ and the cosine sequence exactly. Report a counterexample only if the same interior index strictly beats both endpoints, giving f in the parent basis, the intersection array, and both exact score margins."
  }
}
