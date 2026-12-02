{
  "action": "deepen",
  "reason": "The projective and Dowling searches already cover broad parameter ranges. Gluing unequal binary matroids along a triangle instead of a point tests a different interaction: flats of the same rank can have different contractions, and neighboring deletions let us track whether two negative roots actually collide.",
  "hypothesis": {
    "idea": "Test binary 3-sums of a projective geometry and a graphic matroid, followed by asymmetric deletions. Use V=T⊕A⊕B over F₂ with dim T=2. Take all nonzero columns of T⊕A and all basis vectors and pairwise basis sums of T⊕B, using the same basis for T. Remove the three nonzero columns of T. Start with (dim A,dim B)=(2,3), a rank-7 example, then vary both dimensions independently through ranks 7–9.",
    "why": "The two sides have different flat structures but share three boundary elements before gluing. Deleting a column on each side can alter mixed flag counts in ways that changing the size of one symmetric summand cannot.",
    "compute": "For each base configuration, test all inequivalent deletions of zero, one, or two columns, including pairs on opposite sides. Obtain restriction flats by intersecting the base flats with the surviving ground set, deduplicating, and recomputing binary ranks. Compute H* from BH*=D using exact integers. Prioritize further deletions where adjacent roots approach, but certify a hit only by publishing the surviving binary columns, independently recomputing H* on their ungrouped flat lattice, and showing that the square-free part after removing any factor x has fewer distinct negative roots by Sturm count than its degree."
  }
}
