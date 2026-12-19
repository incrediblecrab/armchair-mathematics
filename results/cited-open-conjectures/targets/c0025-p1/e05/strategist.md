[
  {
    "idea": "Test Sp(2m,2) on nondegenerate symplectic 2-planes for m = 5, 6, 7, 8.",
    "why": "Over F₂ an invariant nondegenerate plane can carry the identity, a transvection, or an element of order 3. All three contribute fixed planes. Neither the PSL Grassmannian calculation nor the Sp quadratic-refinement calculation measures their combined contribution.",
    "compute": "Use natural-module symplectic class representatives g and their centralizer orders; do not enumerate planes. Write B for the symplectic form and N = g−I. A class fixes a plane exactly when one of three tests succeeds: B is nonzero on ker(N) × ker(N); some v in ker(N²) has B(v,Nv)=1; or some v in ker(g²+g+I) has B(v,gv)=1. These exhaust the three actions on a plane because Sp(2,2) ≅ S₃. For each quadratic test it suffices to evaluate on basis vectors and pairwise basis sums.",
    "progress_signal": "For each m, list the classes failing all three tests and sum 1/|C_G(g)| over them. A full sum below 89/325 certifies a counterexample; a subtotal at or above it already excludes that m."
  },
  {
    "idea": "Test PSU(n,2) on unordered orthogonal frames of nonsingular lines for n = 6, 9, 12.",
    "why": "The frame stabilizer has nonsoluble quotient S_n, so the soluble-stabilizer theorem does not apply. An element need not fix any individual line to fix a frame: it can permute the lines in cycles, each with one of three possible scalar products. This gives a route to covering classes that the nonsingular-line tests do not count.",
    "compute": "Enumerate partitions of n with each part d labelled by a scalar a in F₄×. A monomial cycle of length d and scalar product a is a cyclic block with polynomial X^d−a. Keep label products equal to 1 for determinant one; factor the polynomials with multiplicities and deduplicate the resulting elementary-divisor lists. Each list identifies one class in the full unitary isometry group U. SU is transitive on frames because the diagonal frame stabilizer realizes every determinant, so an entire determinant-one U-class is covered or none of it is. Its mass in SU is 3/|C_U(g)|, computable from the unitary centralizer formula.",
    "progress_signal": "Sum these masses once per distinct covered list. Coverage above 236/325 gives the exact certificate δ = 1 − coverage < 89/325. Passing from SU to PSU does not change the proportion, since central scalars fix every frame."
  },
  {
    "idea": "Test A_n on affine structures on the label set: take H = AGL(d,p) ∩ A_n for (n,d,p) = (25,2,5), (27,3,3), (32,5,2).",
    "why": "The precedent is A₈/AGL(3,2), with δ = 13/45. The alternating-group result is asymptotic, and its finite bound for subset stabilizers does not cover these primitive affine subgroups. Testing the full affine stabilizer also tests the most favorable case for every subgroup preserving that affine structure.",
    "compute": "Construct H on the n vectors and take its conjugacy-class representatives. Record the ambient A_n-classes they meet. For cycle type λ with m_i cycles of length i, put z = ∏ i^(m_i) m_i!. A covered unsplit type contributes 2/z. A type with distinct odd lengths splits into two classes of mass 1/z each: distinguish them by the parity of a permutation conjugating the representative to a fixed canonical permutation of that type. Deduplicate before summing; no enumeration of A_n or its cosets is needed.",
    "progress_signal": "For each degree, output the covered cycle types, the halves met for split types, and their total mass. A total strictly above 236/325 certifies a violation; a total at or below it excludes every stabilizer contained in a conjugate of that affine group."
  }
]
