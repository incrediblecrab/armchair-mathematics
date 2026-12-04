REPORT:

**The quadrilateral-glue hypothesis is ruled out.** For every compatible octagon product \(M\) of degree at most \(8\), every octagon seed, every marked boundary edge \(s\), and every integer \(D\ge0\), the expansion of \(M((1+s)/y)^D\) in the glued decagon seed has gapless, log-concave coordinate slices. Hence it is unimodal. This is evidence for seed independence, not a proof of the general conjecture.

I computed the Laurent coefficients by Ptolemy for all 12 triangulations up to polygon symmetry, testing all eight physical edge placements on each representative. Removing initial-seed factors, which only translate exponents, left **1,861,536 marked seed/product cases**.

For the original-coordinate slices, the scan tested **498,381,576 adjacent profile triples** \((L,C,R)\). Write \(B_i=\binom D{K-i}\), zero outside its range. The required determinant is
\[
\left(\sum_i C_iB_i\right)^2-
\left(\sum_i L_iB_i\right)\left(\sum_i R_iB_i\right).
\]
For **498,380,264** triples, at every fixed \(t=i+h\), the sums of \(C_iC_h-L_iR_h\) over successively wider centered intervals were all nonnegative. Since \(B_iB_h\) is symmetric and nonincreasing outwards at fixed \(t\), summation by parts certifies the determinant for **every** \(D,K\).

The remaining **1,312** triples all occupied just two separator exponents, with the left and right flanks supported at opposite ends. For these, whenever the extracted center is positive, AM–GM gives
\[
\frac{G_{q-1}G_{q+1}}{G_q^2}
\le \frac{L_0R_1+L_1R_0}{4C_0C_1}
\le \frac58 .
\]
The bound \(5/8\) was attained. Independently of the determinant checks, the scan verified that the separator-support intervals \([\ell_q,h_q]\) have interval sublevel sets for \(\ell_q\) and interval superlevel sets for \(h_q\), on a gapless range of \(q\). Thus extraction, which retains exactly \(\ell_q\le K\le h_q+D\), cannot create a gap. All **600,489,544** separator rows were themselves gapless and log-concave at \(D=0\); binomial convolution preserves both properties. The \(y\)-exponent is fixed at \(-D\), and the remaining old directions are forced by the alternating vertex grading.

**Rebuildable tight case, not a counterexample.** Number the decagon cyclically \(0,\ldots,9\). Take the ordered seed
\[
(p_{04},p_{05},p_{06},p_{69},p_{79},p_{03},p_{02})
\]
and the monomial \(p_{38}p_{47}^{7}p_{13}^{2}\), where \(p_{02}p_{13}=1+p_{03}\). Direct decagon Ptolemy reconstruction at exponents \((3,q,0,-4,3,2,-2)\) gives **\((1400,280,35)\)** for \(q=-5,-4,-3\). The determinant is \(280^2-1400\cdot35=29{,}400>0\), and the flank-to-center-square ratio is exactly \(5/8\).
