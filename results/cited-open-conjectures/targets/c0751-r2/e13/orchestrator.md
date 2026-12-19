{
  "action": "deepen",
  "reason": "The unrestricted 12-point case has a useful anchor that does not prescribe coordinates. The secant directions form a noncollinear set in the real projective plane, so Sylvester–Gallai gives a projective line containing exactly two directions, d and e. Every occupied affine plane parallel to span(d,e) must then contain collinear sites: a noncollinear triangle would supply a third direction.",
  "hypothesis": {
    "idea": "Test whether this ordinary line rules out every 12-point counterexample with no three collinear sites, starting with the branch where all direction classes have size two.",
    "why": "Without collinear triples, each direction class is a matching of size 2, 4, or 6. The edges of the two anchor classes must be mutually vertex-disjoint, since two incident edges would complete a triangle. Thus their sizes can only be (2,2) or (2,4). In the all-size-two branch this pins four disjoint edges up to relabeling and gives exactly 33 direction classes.",
    "compute": "Enumerate edge-colorings of K12 up to relabeling from these anchors. For each pair of colors, close its forced plane by adding every edge within each connected component and then every edge of each added color; merge planes sharing two colors. At completion, allow larger coplanar color sets than the forced closures, but require every color pair to lie in exactly one plane and every plane graph to have 4, 6, or 8 components. Prune with Melchior’s inequality on the projective color set. Test surviving incidence patterns for real coordinates by exact determinant equalities and inequalties; certify any witness directly by all occupied-line and cross-product counts. Report an exclusion only for branches exhausted."
  }
}
