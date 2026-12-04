{
  "action": "deepen",
  "reason": "The six-dimensional hulls already have an exact multiplicity of −1. Changing the lattice preserves their faces and stabilizers, so we can test every half-lattice repair without guessing which midpoint to add. Importantly, a larger repair can change the multiplicity again; testing only minimal repairs would miss that possibility.",
  "hypothesis": {
    "idea": "One of the two deformed hulls with φ₃=(7,−7,3,1) may retain its negative multiplicity in a Klein-four-invariant overlattice that supplies fixed points on all required faces.",
    "why": "For the character λ with λ(h)=1 and λ(g)=−1, the exact numerator of the multiplicity is D+x−y−z=−4. Both this numerator and the face-witness test can be computed from lattice cosets. The entire half-lattice search has only 2,825 subspaces before filtering for group invariance.",
    "compute": "Budget 30 runs. For each hull, start with its reported lattice L. For every coset c in (½L)/L, count the s-fixed points of mP in c for s=1,h,g,hg and m=0,1,2,3. Apply the defining determinant factors and the signs of λ to obtain its degree-three weight w(c); check w(0)=−4. For each face-orbit representative Q of dimension >1, including P, tabulate the cosets containing a point of Q fixed simultaneously by all of G_Q. Enumerate every invariant subspace W: its overlattice passes exactly when W meets every face table, and its λ-multiplicity is exactly Σ_{c∈W}w(c)/4. If none is negative, report the exact minimum among passing lattices, then test index-two extensions of the minimizers inside ¼L. Independently recount any negative hit from an explicit lattice basis and record a fixed witness for every required face orbit."
  }
}
