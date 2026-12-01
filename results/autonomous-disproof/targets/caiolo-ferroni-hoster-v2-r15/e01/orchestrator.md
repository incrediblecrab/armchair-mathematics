{
  "action": "swarm",
  "reason": "Start with an exact search across several matroid families. Rank 5 gives a cheap failure test: for a palindromic quartic H = a + bx + cx² + bx³ + ax⁴, a negative discriminant b² − 4a(c − 2a) certifies nonreal zeros by substituting y = x + 1/x. Use Sturm counts as the full test, including at higher ranks.",
  "hypothesis": {
    "idea": "Search independently in sparse paving matroids, truncations of direct sums of lines of unequal sizes, and graphic or cographic matroids with dense and sparse blocks.",
    "why": "These families vary different parts of the flat lattice: sparse paving changes the hyperplanes, unequal lines concentrate points in low-rank flats, and graph blocks introduce dependencies at several ranks. The first two also permit parameter sweeps by grouping flats of the same type.",
    "compute": "Write Z_a(s,t) = a^rk(t/s). The twisted kernel is Z_{-x}^{-1} Z_{-1}, so (Z_{-1} − x Z_{-x}) H* = (1−x) Z_{-x}. For fixed top t, initialize H*(t,t)=1 and compute H*(s,t)=(-x)^d + Σ_{s<w≤t} (-1)^{k+1}(1+x+⋯+x^k)H*(w,t), where d=rk(t/s) and k=rk(w/s). Test ranks 5 and 6 first, then higher ranks where type counts are available. For any hit, retain the explicit matroid and parameters, recompute its polynomial independently by Möbius inversion from the definitions, and certify the root count exactly."
  }
}
