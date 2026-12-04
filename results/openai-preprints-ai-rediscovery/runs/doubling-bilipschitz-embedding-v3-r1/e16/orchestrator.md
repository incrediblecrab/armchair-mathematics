{
  "action": "deepen",
  "direction": "P",
  "reason": "Test whether the box-vertex embedding survives one unrestricted real coordinate without any face-completion assumption. This isolates a gap between the verified vertex and full-face results: a doubling sample need not stay doubling when projected onto its vertex labels.",
  "hypothesis": {
    "idea": "Every finite b-doubling sample of points (t_x,v_x), with t_x real and v_x a vertex of one weighted orthogonal box, has dimension and distortion bounds depending only on b. Keep t_x as an output coordinate; the other coordinates need only separate pairs with |t_x−t_y| < dist(x,y)/2.",
    "why": "For those remaining pairs the vertex displacement is at least √3·dist(x,y)/2, and squared vertex distance is a metric. Within a horizontal interval of length r, an r-separated family of vertex labels in a vertex ball of radius O(r) lifts to an r-separated family in a source ball of radius O(r). Thus local color counts follow from source doubling without projecting the whole sample or filling missing segments.",
    "compute": "Construct slab charts at dyadic scale r using capped squared vertex distances divided by r. Test the gluing estimate first on pairs with identical vertex labels: ordinary interpolation can spend O(|t_x−t_y|) at every scale. Seek a coherent choice of slab charts whose summed variation is O(|t_x−t_y|) independent of scale count, then combine it with the quadratic vertex increment bound and verify separation on the remaining pairs."
  }
}
