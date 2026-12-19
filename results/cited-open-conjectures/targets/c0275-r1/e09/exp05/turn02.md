REPORT:

No counterexample. **All 149 generic lifts of the resolved Pappus dual**, up to reversing \(g\), gave
\[
\det S_q=\Phi_3(t)^{21}\Phi_9(t)^{13}=[9]_t^{13}[3]_t^8,\qquad t=q^2.
\]
The 149 face matrices had **104 distinct multisets of diagonal \(h\)-polynomials**. The determinant stayed fixed even as the bounded faces changed.

To reconstruct the test, take \(A,B,C=(0,0),(1,0),(3,0)\), \(D,E,F=(0,1),(2,1),(7,1)\), and \(X=AE\cap BD,\ Y=AF\cap CD,\ Z=BF\cap CE\). Change only the increasing chirotope entry \(\chi(X,Y,Z)\) from zero to \(+\). The eight retained incidences force \(X,Y,Z\) collinear by Pappus, so this resolution is nonrealizable. Fixing \(\chi(A,B,g)=+\), exactly 149 of \(2^{19}\) cocircuit-sign assignments passed the full chirotope axioms. After dualizing, every feasible vertex had six independent zeros, certifying normal crossings, and each lift had 20 bounded topes.

For every lift, the determinant computed from common-face counts had **zero remainder over \(\mathbb Z[t]\)** modulo both \(\Phi_3^{21}\) and \(\Phi_9^{13}\). Their coprime product has degree 120, the determinant’s degree bound; its constant term was 1. This certifies the whole polynomial, not just selected evaluations. Independently, the flat-lattice calculation gave exponent 13 at the empty flat and 1 at each of eight circuit-hyperplanes.

The local projection also gave the predicted residual diagonal \(\prod_{i\in K}(1-b_i^2)/(1-b_K^2)\) for either antipodal word. Cross-block cancellation was checked separately: all 3,376 ordinary-tope restrictions and all 7,168 completions from distinct circuit-hyperplanes avoided both exceptional words. **Lift independence holds throughout this exhaustive family**; the computation does not settle formula (2) for arbitrary affine oriented matroids.
