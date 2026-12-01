I know of no pre-May-2026 counterexample. **H3 has the clearest literature match:** the entire proposed segment is a classical family of arrangements. **H1** combines two established constructions, and its flag correction can be written explicitly. **H2** is a standard matroid free product with a design small enough to specify without a block table. None of these identifications proves or refutes the conjecture.

**H1 — Lifted rank-metric codes and matroid erections.** The relevant coding constructions are the maximum-rank-distance codes of Delsarte (1978) and Gabidulin (1985), and the graph lifting of Silva, Kschischang and Kötter (2008). The useful identity is
\[
\dim(\operatorname{graph} A\cap\operatorname{graph} B)=\dim\ker(A-B).
\]
For a fixed triple, the maps \(az+bz^q\) form a \(3\times3\) rank-metric code of minimum rank distance two; fixing the \(z^{q^2}\) coefficient translates that code. For triples sharing two labels, the third labels differ, so the difference is a nonzero linearized polynomial of \(q\)-degree two and has kernel dimension at most two. This gives the required intersection bounds. I do not know a reference for the **triple-sum assignment** itself.

The matroid operation is best justified by Crapo’s *Erecting geometries* (1970), or Knuth’s *Random matroids* (1975), rather than by circuit-hyperplane tightening: the proposed blocks are not uniform. Apply the erection criterion to the common rank-five truncation. Each new block is closed under spans of sets of rank at most four, and each rank-five basis is assigned exactly once, either to a new block or to its retained old hyperplane.

There is a short exact correction for **every** flag count needed in the experiment. Write \(L_{d,e}=L(\mathbb F_q^d)\times B_e\), and let \(f_T\) count flags with internal ranks \(T\). For \(T\subseteq\{1,2,3,4\}\), one block gives
\[
\Delta f_{T\cup\{5\}}
=f_T(L_{3,3})-(q^2+q+1)f_T(L_{2,3})-3f_T(L_{3,2}),
\qquad \Delta f_T=0.
\]
The two subtractions are the old hyperplanes obtained by choosing a line in the core plane or dropping one free point. No rank-five terminus is removed twice, so the correction is exactly additive in \(k\). The product-lattice Möbius formula gives \(\mu(L_{3,3})=q^3\), an independent sign and magnitude check.

**H2 — Crapo–Schmitt free product and the small Witt design.** Crapo and Schmitt’s *The free product of matroids* (2005) gives the rank-deficiency/nullity construction in the question. The order of the factors matters. For a proper \(P\)-flat \(X\), the strict inequality in the proposed flat test is essential: at equality, adding a core element cannot raise the rank. Once a flag reaches \(X=E(P)\), it stays there and its remaining coordinates form a flag of \(W\)-flats.

For a reproducible mask model, use the small Witt design (Witt, 1938): its 132 hexads are the distinct supports of weight-six words of the extended ternary Golay code. One construction is to extend the length-11 ternary quadratic-residue code by a coordinate making the sum zero. Then \(r_W(Y)=\min(6,|Y|)\) except on a hexad, where it is five. On the geometry side, compress repetitions in each projected flag before using a Gaussian multinomial. Deleting \(p\) removes **only the atom**, not higher flats containing it. Thus only a projected flag with a rank-one step needs a subtraction; fixing that step to \(p\) leaves a Gaussian flag count in the five-dimensional quotient. This gives a direct symbolic alternative to 16-value interpolation. The free-product result supplies no root-inheritance statement from either minor.

**H3 — Orlik–Solomon intermediate arrangements and Dowling lattices.** In standard notation the family is \(\mathcal A_r^k(m)\), between the reflection arrangements of \(G(m,m,r)\) and \(G(m,1,r)\). Orlik and Terao’s *Arrangements of Hyperplanes* (1992) is a standard reference; the full endpoint is the cyclic-group Dowling lattice \(Q_r(C_m)\) of Dowling (1973). Its group-labeled partitions give precisely the relative phases in the proposal.

The affine identity holds already for each flag number: a flag either has no singleton zero block or identifies one coordinate uniquely, even if that singleton persists across several ranks. Thus \(f_T(r)-f_T(0)\), with argument denoting the number of marks, must be divisible by \(r\). A second independent check on the flat enumeration is the intermediate arrangement’s characteristic polynomial:
\[
\chi(t)=
\bigl(t-((r-1)(m-1)+k)\bigr)
\prod_{i=0}^{r-2}(t-1-im).
\]
This checks the lattice computation, not dual Chow real-rootedness.

**Exact root test.** For H1 or H3, a common interlacer of the endpoint gamma polynomials, when they have equal degree and positive leading coefficients, suffices to exclude the whole segment. Failure of interlacing is not a witness. For a parameter sweep by Sturm’s theorem, test degree drops and collisions separately; also track \(G(0)\) if counting *negative* roots, since a root can cross zero without a collision. A Sturm deficit for a specialized square-free factor certifies a nonreal gamma root, which cannot lift to a real \(x\) under \(t=x/(1+x)^2\). I have no specialized polynomial with such a deficit to report.
