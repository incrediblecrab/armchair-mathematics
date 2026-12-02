{
  "action": "deepen",
  "reason": "The single-interface cap test leaves a specific gap: two faces of the same untouched core can constrain the same core vertices. Their exterior color labels can be permuted independently, so an exact test can distinguish a genuine conflict from one caused by fixing the relative labels.",
  "hypothesis": {
    "idea": "Search rim-meeting connected untouched cores U with exactly one cycle and contacts on both sides. Test whether an interior filling and an exterior filling can jointly defeat every coloring of U.",
    "why": "The two faces of a unicyclic core give the smallest setting with this interaction. No centered face disjoint from U can couple the two sides directly; their only interaction is through the colors seen at U. This allows fillings to be tested separately and recombined exactly.",
    "compute": "Start with high-deficit cores on 8–10 vertices. For each compatible filling, center every bounded face disjoint from U and retain assemblies where U is exactly the untouched set. On each side enumerate terminal color patterns up to relabeling, requiring only that centered-face corners be rainbow. Join the two tables over all relative color permutations and all maps on U; at each u count the union of colors on its actual neighbors on both sides and in U. Reject an assembly only if this entire join is empty. For any empty join, output the bounded faces and center indices and independently verify zero unrestricted colorings on the expanded graph."
  }
}
