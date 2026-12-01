```python
# Before computing, here are the counterexample constructions I recall and how
# I would (or would not) try to transfer them.
#
# * Even the independence-complex h-polynomial of a uniform matroid need not
#   be real-rooted: the rank-two examples already show this. Changing the
#   invariant matters: uniform matroids are proved safe for dual Chow, so I
#   would use them as building blocks, not as candidates by themselves.
# * The claw has a non-real-rooted independence polynomial: including its
#   center and excluding its center give very different families of sets.
#   An analogue worth trying is a matroid with a distinguished flat whose
#   lower and upper intervals have very different sizes.
# * Reeve's empty lattice tetrahedra have h*-polynomials with an internal
#   gap. Stanley's nonunimodal Gorenstein h-vector construction uses a
#   trivial extension, combining a graded Hilbert function with its reversal.
#   Neither gap-making mechanism transfers literally: matroid dual Chow
#   polynomials are gamma-positive. Mixing contributions with very different
#   root scales, however, can spoil real-rootedness even with positive gamma.
# * Gal's flag-sphere counterexamples to real-rootedness use joins and edge
#   subdivisions. The useful analogue is to start with decomposable objects
#   and change selected intervals. Direct sum, truncation, and putting new
#   points freely on a specified flat all preserve matroidality.
# * Brändén's and Stembridge's counterexamples to the Neggers–Stanley
#   real-rootedness conjectures concern descent enumerators of linear
#   extensions. Here too there is a descent enumerator, but only those of
#   geometric lattices qualify; an arbitrary labeled poset is not enough.
# * The attached paper's EL-shellable counterexample is especially pertinent:
#   positivity of its flag h-vector does not suffice. I would look for the
#   same obstruction in the gamma-polynomial of an actual lattice of flats,
#   not assume that taking a geometric lattice containing the poset transfers
#   its polynomial.
#
# Plan: use symmetry to count intervals in families much larger than can be
# enumerated flat by flat. Screen the resulting gamma-polynomials, but accept
# a hit only with reconstructible matroid data and an exact root certificate.
print("Starting with symmetry-compressed families and exact gamma coefficients.")
```
