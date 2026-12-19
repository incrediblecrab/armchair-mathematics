REPORT:
**No counterexample was found.** The proposed family reduces exactly to three nonjoint matrices, up to relabeling and transposition. Independent rank-two and rank-three searches found no Frobenius norm above \(1\). The family looks unpromising, but the searches do not prove Eq. (20) for those three matrices or in general.

For the seed, the 32 Alice signs modulo negation gave \(42\sum_y|(s^TM)_y|=14,30,42\) with multiplicities \(6,6,20\), respectively. Thus **\(\beta_C=1\) exactly**. The residue cost was \(12/7<2\), confirming that the seed has no joint coupling. Its minimum weight on nonjoint admissible boxes in any convex decomposition is exactly \(3/7\); nondecomposability alone does not produce a violation.

The exact vertex enumeration gave **297 translation-invariant vertices**, in orbits of sizes \(27,216,54\). Removing translation invariance gave **7,425 vertices**: 81 deterministic joint atoms and three nonjoint orbits of sizes \(5{,}184,1{,}728,432\). The atoms obey Eq. (20) by the CHSH bound. Since the Frobenius norm is convex in \(M\) and every admissible matrix has \(\beta_C=1\), a violation anywhere in this family would imply one at a representative of those three remaining orbits.

The clearest exact test distinguished **beating every joint box** from **beating the classical bound**. Orient the edges as \(A_0\to B_0\to A_1\to B_1\to A_0\) and give each oriented pair \((i,j)\) probability \(((j-i)\bmod 3)/9\), with residues \(0,1,2\). Use planar trines with angles \(2\pi i/3\) plus offsets \(0,3\pi/2\) for Alice and \(3\pi/4,5\pi/4\) for Bob. At \(W=I_2/\sqrt2\), this box beats the best joint box by exactly \((9-5\sqrt3)/24>0\). Yet its projected score already equals its Frobenius norm, and
\[
U^TMV=\left(\frac{\sqrt6}{12}+\frac{\sqrt2}{4}\right)I_2,\qquad
\|U^TMV\|_F^2=\frac{2+\sqrt3}{6}<1=\beta_C^2.
\]

As a separate exact check, for the seed and each nonjoint representative, **115,200 independently signed Alice lists per rank** were certified against *every* Bob configuration. The lists used five rational directions in each of ranks two and three, with distinct lines within each triple. The largest certified squared upper bound was \(994971/1000000<1\). This rules out a finite set of genuinely split configurations without discretizing Bob; the unresolved step is an upper bound for arbitrary Alice directions on the three representatives.
