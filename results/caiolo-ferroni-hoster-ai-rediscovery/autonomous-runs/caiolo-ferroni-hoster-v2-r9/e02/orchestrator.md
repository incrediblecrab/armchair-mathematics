{
  "action": "team",
  "reason": "The strongest exclusions concern families with substantial symmetry. Test three ways to vary contraction lattices: large paving hyperplanes, graphic separators, and nested rank constraints. Each permits exact flag counting without enumerating every labeled flat.",
  "hypothesis": {
    "idea": "A first failure may occur when distinct flat types contribute gamma polynomials that do not share an interlacing. Search for a root-count deficit in an actual matroid, not merely a failure of interlacing.",
    "why": "Paving matroids give an additive control: a flag meets at most one hyperplane, so corrections to the uniform flag counts add. Clique sums and nested matroids test what happens when a flag can encounter several exceptional flats.",
    "compute": "1. For ranks 5–10, compute the correction from one size-k paving hyperplane using the rank-r truncation of U_{r-1,k} ⊕ U_{n-k,n-k}. Sum corrections for explicit block systems in which every (r−1)-subset belongs to exactly one block; include sparse paving as k=r. 2. Test graphic and cographic matroids of unequal cliques glued along a triangle, both retaining and deleting the triangle edges. 3. Test nested matroids built from words of coloop additions and free extensions; vary the lengths of successive runs independently and group subsets by block cardinalities. For any candidate, specify the blocks, graph, or word, recompute H* from W on the explicit flat lattice, and certify that its square-free part has fewer distinct nonpositive roots than its degree by exact Sturm count."
  }
}
