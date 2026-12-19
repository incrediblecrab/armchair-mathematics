{
  "action": "deepen",
  "reason": "The two remaining (x,y)=(5,7) cases can be tested together without enumerating heavy trees. They both have h=11, and there are only five light-block shapes up to relabeling.",
  "hypothesis": {
    "idea": "Test whether any labeled heavy tree H on the five X heads and seven Y tails admits a completion in which all eleven heavy arcs are critical. Leave H variable and fix only F.",
    "why": "F contains a three-edge matching. For ℓ=3 that fixes F. For ℓ=4 the extra edge has zero, one, or two endpoints on the matching; the one-endpoint case splits according to which side it meets. These five cases are exhaustive. Every nonheavy arc is automatically critical by degree.",
    "compute": "For each F shape, encode the internal arcs and H with the prescribed degrees and tree constraint. For each selected heavy arc u→v, require a partition A,S,B with u in A, v in B, |S|=2, and no other selected A→B arc. Enforce strong connectivity by cut generation: whenever a two-vertex deletion disconnects a model, take a sink component of the remainder and require an arc from it to its surviving complement. This clause is valid for every H, not just the rejected tree. Run each shape to a model or proved UNSAT. For a model, return the arc list, degree pairs, reachability checks for every |S|≤2, and a deletion separator for every arc."
  }
}
