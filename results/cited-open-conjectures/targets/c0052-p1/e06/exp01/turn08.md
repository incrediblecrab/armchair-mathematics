REPORT:
**The stability-preserver hypothesis is false, but no counterexample to Lin–Ma’s conjecture was found.** A doubleton block destroys stability even for a homogeneous stable input with nonnegative coefficients and the required \(Y,Z\) symmetry. In contrast, all 361 nonzero slices of the eight selected actual words had only simple negative zeros.

**Exact obstruction.** In even input parity, take
\[
P=(240Y+7Z)^6(X+Z)^5(7Y+240Z)^6(X+Y)^5.
\]
Each linear factor is stable. Apply the block determinant for \(r=2\) to \(xP(x^2,y^2,z^2)\), strip the output factor \(x\), and restrict the reduced output to the positive-direction line
\[
(X,Y,Z)=(s-33,\ s+1/8,\ s+31).
\]
Divide out each displayed linear factor on this line to its input multiplicity minus two. These account for 14 real roots with multiplicity. The primitive residual has degree nine and ascending coefficients
\[
(53326899485358,\ 334810182281603,\ 7387155611193,\ -1953505557513591,\
148039778184753,\ 16341565547580,\ -776896758624,\ -48493939712,\
660234240,\ 35389440).
\]
It is square-free, with Sturm variations \((8,5,1)\) at \((-\infty,0,+\infty)\). Thus the full restriction has **\(14+(8-1)=21\) real roots out of 23**, leaving one nonreal conjugate pair. The determinant and the differential formula for the doubleton gave the same residual.

The marked-product factorization itself is correct: writing \(D_j,O_j\) for the diagonal entry and the magnitude of the off-diagonal entry in column \(j\), one has \(O_j/(D_j+O_j)=h_j/n_j\). The determinant is therefore \(\prod_j(D_j+O_j)(1-\sum_j h_j/n_j)\), and the last factor equals \(\frac1r\sum_j a_jh_j/n_j\). What fails is preservation on sums of monomials. All 92,448 initial rational-line Sturm tests passed before the obstruction was found.

**Actual words.** Among 10,000 ordered size-44 prefixes, the five closest to the symmetric witness by normalized local derivatives were each followed by a doubleton. All 115 nonzero slices passed full Sturm counts, accounting for 1,380 simple negative zeros. The closest resulting word was \((2,9,7,4,6,5,4,7,2)\). Three size-164 words—nine repetitions of \((1,2,3,3,4,5)\), \((1,8,9)\), or \((2,4,12)\), followed by a doubleton—gave another 246 nonzero slices and 10,209 simple negative zeros, certified by exact sign isolation and reciprocity. The evidence still favors slice real-rootedness; the obstruction rules out the proposed proof on the full stable cone.
