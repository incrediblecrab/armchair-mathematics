{
  "action": "deepen",
  "reason": "Test whether bounded face dimension can replace bounded support. Even the vertices of a one-dimensional cubical complex can differ in arbitrarily many coordinates, so sparse peeling does not give a uniform chart.",
  "direction": "P",
  "hypothesis": {
    "idea": "Prove a dimension and distortion bound depending only on b and s for every b-doubling union of closed coordinate faces of a box ∏[0,wᵢ], with at most s free coordinates per face. Use the Hilbert chord distance, not the path distance.",
    "why": "On vertices, squared chord distance is weighted Hamming distance, so Assouad’s theorem applies to its square root. For the induction, let h be the distance from x in the j-skeleton to the (j−1)-skeleton. Within h/4, all j free coordinates of x stay free. Nearby points can lie on different parallel faces, but resetting their free coordinates to those of x stays in the complex. Their binary projections therefore form an isometric slice of the doubling set. A chart for this slice together with the j free coordinates charts the ball.",
    "compute": "Formalize the slice lemma first, including unequal widths and arbitrarily close parallel faces. Then prove quantitative Whitney gluing: extend the lower-skeleton chart for pairs far apart relative to their heights, use colored local charts for close pairs, and use radius-net detectors at intermediate distances. Track bounds independent of the number of faces and the smallest width; do not assume that completing an arbitrary subset to whole faces preserves doubling."
  }
}
