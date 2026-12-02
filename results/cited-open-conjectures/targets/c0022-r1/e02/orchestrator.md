{
  "action": "deepen",
  "reason": "The first round did not report a systematic check of realized sporadic intersection arrays. Each array can test not only the original graph but also new graph metrics obtained by joining vertices at a union of its distances.",
  "hypothesis": {
    "idea": "A sporadic graph, or a distance-regular union of its distance relations, has an interior score strictly above both endpoint scores.",
    "why": "Changing adjacency can change both the distance layers and the eigenspace supplying θ₁. The endpoint result for the original metric therefore does not exclude a counterexample on the same vertex set. A named parent graph and a set of distances specify an explicit object.",
    "compute": "Start with the Biggs–Smith, Foster, and Ivanov–Ivanov–Faradžev graphs, then cover other sourced sporadic arrays of diameter at least 5. Test the original adjacency first. For parent diameter at most 12, enumerate all nonempty distance sets S; above 12, test singletons and pairs. For B=Σ_{s∈S}A_s, use multiplication by B in the distance-matrix basis to find the new layers from A₀. Reject disconnected unions, diameter below 5, and any layer whose constituent relations have unequal neighbor counts into another or the same layer. Deduplicate surviving intersection arrays. Isolate the second-largest root of each layer characteristic polynomial, compute its cosines by recurrence, and test both D(i,d−1)>0 and D(i,d)>0 at the same interior i using exact algebraic signs. For a hit, retain the parent, S, new array, root isolator, and both sign certificates; otherwise report the arrays covered and the closest simultaneous miss."
  }
}
