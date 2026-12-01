```python
print("""Constructions I recall before computing:
- Gal used flag triangulations of spheres, with joins and edge subdivisions, to obtain non-real-rooted h-polynomials. A join alone just multiplies h-polynomials; a subdivision adds a shifted link polynomial. The matroid deletion formula likewise adds products of interval polynomials. A sum of real-rooted terms need not be real-rooted without interlacing.
- Brändén and Stembridge produced counterexamples to versions of the Neggers–Stanley conjecture for descent polynomials of linear extensions, including naturally labeled posets. Here the flag h-numbers also count descents, but on maximal chains of geometric lattices. One cannot transfer a bad descent enumerator without realizing the appropriate flag counts.
- Ferroni used sparse paving matroids with many circuit-hyperplanes to disprove Ehrhart positivity for matroid polytopes. That concerns coefficient signs, not real-rootedness, but the useful construction is to change many flats of one rank in a controlled way. Relaxations, truncations, and matroids with one large exceptional flat give related ways to vary flag counts.
- The supplied paper itself gives an EL-shellable poset with a non-real-rooted dual Chow polynomial. EL-shellability is not the missing test: a lattice of flats must be geometric. I would try to imitate the example's gamma-coefficient imbalance with actual matroid operations, not assume its poset is a matroid.

I will use the gamma-polynomial for the search: a nonreal gamma zero certifies failure, since a nonpositive real x other than -1 maps to a nonpositive real x/(1+x)^2. In particular a quadratic gamma-polynomial admits a simple exact discriminant test.""")
```

