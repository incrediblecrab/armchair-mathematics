{
  "action": "deepen",
  "reason": "Two-witness anchors cannot give a counterexample, for any n. If the anchor lies in exactly two distinct translates A and B of D, every selected hole lies in A or B. Put O=A∩B. Match holes exclusive to A with holes exclusive to B by complementing their part in O and mapping their nonempty exterior part through a fixed bijection A\\B → B\\A. Each matched union contains O, hence the anchor, but fits in neither A nor B. At most one hole per pair can be selected; adding the common holes gives exactly the upper bound 2^d.",
  "hypothesis": {
    "idea": "Test whether three-witness anchors also preclude strict excess, starting at n=31. This is the first anchor size not settled by the matching argument.",
    "why": "For an anchor mask T of size three, classify each eligible mask M by its trace M∩T. All traces of size at least two meet each other. A two-element trace can conflict only with the singleton trace at the omitted index. Thus only the three singleton-trace classes require branching.",
    "compute": "Enumerate affine representatives D at n=31 in increasing d. Test only triples T with M(⋂_{t∈T}(D+t))=T, and retain masks meeting T with at least three witnesses. Prune when their total multiplicity is at most 2^d. Otherwise optimize exactly over the singleton-trace classes using full-mask disjointness for conflicts; add every compatible larger-trace mask at its exact multiplicity. For any strict excess, output D and the selected masks, then independently enumerate their holes and verify the count and pairwise compatibility."
  }
}
