```python
# Before computing: constructions I recall and how they might transfer.
#
# * Even the graphic matroid of a cycle has non-real characteristic roots:
#   its characteristic polynomial is the cycle's chromatic polynomial divided
#   by the number-of-colors variable. Sokal's generalized theta graphs take
#   this much further, by putting many paths in parallel between two vertices.
#   This suggests trying parallel connections of circuits with unequal sizes.
#   Parallel copies of individual elements, however, cannot change a flat lattice.
# * A uniform matroid's independent-set enumerator can have non-real roots
#   (already in rank two). This does NOT transfer by simply using the same
#   matroid: Corollary 6.11 proves the dual Chow conjecture for uniforms.
# * Brändén's and Stembridge's counterexamples to versions of the
#   Neggers–Stanley conjecture use descent enumerators of labeled posets.
#   Descent-set correlations are relevant here through Theorem 4.9, but the
#   labeling has to come from a geometric lattice; an arbitrary labeled
#   poset cannot be substituted.
# * Gal's counterexamples to real-rootedness for flag spheres use operations
#   including joins and edge subdivisions. The useful idea is to deform a
#   polynomial with multiple or nearly coincident roots. There is no general
#   matroid operation realizing an arbitrary edge subdivision of a flat lattice.
# * Stanley's nonunimodal Gorenstein Hilbert function (1,13,12,13,1) comes
#   from combining a level algebra with its shifted dual. It warns against
#   inferring root properties from symmetry, but nonunimodality itself is
#   impossible here: geometric lattices have nonnegative flag h-vectors.
# * Most directly, CFH Remark 7.4 gives an EL-shellable non-real-rooted
#   example, despite gamma-positivity. One can try to reproduce its failure
#   of the quadratic gamma discriminant, not assume its poset is a matroid.
#
# Search idea: high-order projective geometries approach a multiple-root
# limit after normalization. Change their geometry by truncation, restriction,
# or attachment of a second component. Use exact flat counts throughout.
import os, tempfile
p = tempfile.mkdtemp(prefix="cfh_search_")
print("Work directory:", p)
```

