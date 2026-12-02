**The Witt-design mixtures do not give a counterexample.** Over all 289,180 parameter pairs, the exact minimum of \(\gamma_1^2-4\gamma_0\gamma_2\) is **\(92{,}477{,}157{,}840\)**, attained at \((a,b)=(759,0)\). I have no counterexample from the other two families; the literature leads below give controls for testing them, not evidence that the conjecture holds in general.

**1. Witt design and paving matroids.** Assmus and Key’s *Designs and Their Codes* is a classical source for the Golay-code/Witt-design construction. For this test one does not need to generate the code: the intersection bound ensures that no two blocks replace the same uniform hyperplane.

Here is the calculation from the supplied definitions. Write \([j]_x=1+\cdots+x^{j-1}\). On an interval of rank \(d\), put \(C_{st}=(-x)^d\) and \(Q_{st}=(-1)^d[d+1]_x\). Then \(H^*=Q^{-1}C\): indeed, the twisted reversed kernel is \(C^{-1}\zeta^{\rm sgn}\), and \(Q=(xC-\zeta^{\rm sgn})/(x-1)\).

For reproducibility, let \(f_j\) be the bottom-to-top entry of \(Q^{-1}\) on a Boolean interval of rank \(j\). Set \(f_0=1\) and compute
\[
f_j=-\sum_{i<j}\binom ji f_i(-1)^{j-i}[j-i+1]_x,\qquad v_i=f_i[6-i]_x.
\]
The uniform polynomial is \(\sum_{i=0}^5(-1)^{5-i}\binom{24}{i}v_i\). A size-\(h\) block changes it by \(\sum_{i=0}^4(-1)^i\binom hi v_i-\binom h5 f_5\): the first term is the new coatom’s contribution and the second removes its old coatoms. In the basis \(x^j(1+x)^{5-2j}\), this gives
\[
(\gamma_0,\gamma_1,\gamma_2)
=(33649,994498,1767019)-a(21,862,1895)-b(6,270,634).
\]
To see the minimum without a numerical search, put \(c=759-a-b\). The vector becomes
\[
(17710,340240,328714)+c(21,862,1895)+b(15,592,1261).
\]
Substitution into the discriminant gives strictly positive coefficients on \(b,c,b^2,bc,c^2\), so its minimum is its constant term. All three \(\gamma_i\) are positive. Thus the gamma quadratic has two negative roots, and \(H^*(x)=(1+x)^5\Gamma(x/(1+x)^2)\) has only negative real roots. This excludes **any** choices of intact and shortened octads with those counts, not just lexicographic choices.

**2. Projective-plane triangle matroids.** The classical model is the *hemi-icosahedron*, the antipodal quotient of the icosahedron. Its rotations induce an \(A_5\) action on the six vertices, useful for reducing the addition sets. Kalai’s *Enumeration of \(\mathbb Q\)-acyclic simplicial complexes* is a relevant source for torsion in simplicial spanning trees. Here there is a stronger control than comparing ranks: in an integral cycle basis of \(K_6\), the ten boundary columns of \(P\) have Smith factors **nine \(1\)’s and one \(2\)**. Indeed, the graph cycle lattice has rank ten, and its quotient by those boundaries is \(H_1(\mathbb{RP}^2;\mathbb Z)=\mathbb Z/2\). This forces ranks 9 and 10 over \(\mathbb F_2\) and \(\mathbb F_3\), respectively. Björner’s classical EL-labeling of geometric lattices is the relevant prior technique for the subsequent flag count.

**3. Binary quadratic fibers.** D. E. Taylor’s *The Geometry of the Classical Groups* is a classical reference for the quadratic-space types and Witt extension theorem. The key implementation detail is to record, for each subspace \(W\), **whether \(q\) vanishes on the radical \(R\) of its polar form**. Only when it vanishes does \(q\) descend to \(W/R\) with an Arf invariant; dimension and polar rank alone do not classify the restrictions. A direct flat test then uses the same hyperplane-type table: a nonzero \(W\) is spanned by its selected points exactly when every hyperplane of \(W\) contains strictly fewer selected points than \(W\). Apply that test **after** counting subspaces in the full subspace lattice, since the flag divisor counts intermediate subspaces whether or not they are flat spans. I do not have a verified Sturm deficit for either fiber.
