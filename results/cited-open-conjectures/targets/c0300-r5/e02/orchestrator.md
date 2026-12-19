{
  "action": "team",
  "reason": "The chain certificates handle two adjacent ports, whose joint law is fixed by their marginals. Nonadjacent ports have a free parameter: how often both are selected. An attachment that forces this overlap outside its feasible range could refute the fractional extension even when the independence bound holds.",
  "hypothesis": {
    "idea": "Test three routes in parallel: a two-edge path that forces excess overlap, a three-edge join with incompatible terminal laws, and a small obstruction missed by the named families.",
    "why": "Marginals can be thinned to exactly 3/8. Adding a vertex adjacent to nonadjacent ports x and y is then feasible exactly when some coloring has P(x and y selected) ≥ 1/8: the new vertex needs 3/8 probability on which neither port is selected.",
    "compute": "1. On small feasible patches, maximize the overlap for each cofacial nonadjacent pair of degree at most two. If the exact maximum is below 1/8, add the common neighbor. 2. Delete one vertex from each of two tight cubic rings (L = 8, 12, 16), match their exposed triples in planar orders, and test the joined graphs by fractional-coloring LP. 3. Enumerate small 2-connected triangle-free subcubic planar graphs, including subdivisions of cubic multigraphs with parallel edges. For any failure, return an edge list and nonnegative integer weights w, and verify by exact independent-set enumeration that 8 max_I w(I) < 3 sum_v w(v)."
  }
}
