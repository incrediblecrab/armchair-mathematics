{
  "action": "deepen",
  "reason": "Prove the missing converse to `P_of_uniform_finite`: if uniform finite bounds fail at one doubling constant, a single doubling subset witnesses `¬ P`. This would make the finite criterion exact without claiming either direction is settled.",
  "direction": "bound",
  "hypothesis": {
    "idea": "Choose a finite obstruction Fₙ of doubling bound b failing dimension n at distortion n+1. Translate and rescale it to a cluster Cₙ of diameter at most tₙ/16 containing tₙe₀, where tₙ = 16⁻ⁿ. Take the union of the clusters and the origin.",
    "why": "The union should have doubling bound max(b,2). A ball meeting only one cluster and not the origin inherits that cluster’s cover. Otherwise, take the least index n it meets. Points of Cₙ have norm at least 15tₙ/16; the origin and all later clusters have norm at most 17tₙ/256. Meeting both forces 2r > tₙ/2. Thus the anchor tₙe₀ and the origin cover the ball at radius r/2. A ball meeting no cluster needs only the origin.",
    "compute": "Formalize the gluing bound first, then restrict any proposed union embedding of dimension k and distortion D to Cₙ with n ≥ k and n+1 ≥ D. Undo the similarity and pad the target with zeros to contradict the defining obstruction for Fₙ."
  }
}
