{
  "action": "synth",
  "reason": "The Golay Cartesian square has the desired strict reversal but fails distance-regularity. Changing its adjacency can change both properties. The orbital-union method from the flag search lets us test these changes exactly using only 36 relation classes.",
  "hypothesis": {
    "idea": "Some coordinate-swap-invariant union of distance-pair relations on the square of the diameter-seven Golay graph is distance-regular and has a strict interior winner.",
    "why": "On ordered vertex pairs, an edge rule can depend on the unordered pair of coordinate distances {a,b}. Mixed-coordinate edges can change the unequal backward counts that disqualify Cartesian adjacency. The original scores do not carry over; each surviving graph needs its own certificate.",
    "compute": "Derive the 36 class multiplication matrices from the known Golay intersection array by taking tensor products and merging swapped classes. Search subsets of the 35 nonidentity classes. To prune exactly, fix a class h required to lie beyond distance 4: reject any partial edge set whose first four adjacency powers already reach h, since adding edges cannot undo that. For each connected survivor, compute its distance shells and test whether the backward, same-shell and forward neighbor counts are constant on every shell. For each distance-regular survivor, isolate its own θ₁ and compare every eligible interior score strictly against both endpoints. Report a winning edge rule and exact signs, or an exhaustive exclusion for this family."
  }
}
