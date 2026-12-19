REPORT:

**No counterexample.** For every compatible octagon product of total degree at most 8, in every initial triangulation and with any one boundary edge marked, every coordinate slice was log-concave and unimodal for **all real \(s>0\)**. The tilted-failure hypothesis is ruled out in that range, not just at sampled weights. This favors seed independence but does not settle it.

The exact Ptolemy scan covered 12 triangulation representatives and 232,692 nonconstant products after removing seed factors, which only translate slices. All 38,746,459 nonempty slices in directions not forced by the vertex grading were gapless. Of 62,297,697 positive-flank triples, only 164 had a determinant \(F_q^2-F_{q-1}F_{q+1}\) with a negative coefficient. For 152, shifting by \(s=1+u\) on the upper half-line and applying the same test to the reciprocal polynomial on the lower half-line certified nonnegativity. Exact real-root isolation and rational sign tests certified the remaining 12. Gapless log-concavity excludes a descent followed by an ascent at the same weight. Testing \(p_{07}=s\) suffices: vertex rescaling moves the mark to any boundary edge, transforming a row into \(s^{A+Bq}F_q(s^{\pm1})\), which preserves the determinant sign.

**The recorded extremal family also admits an all-powers exclusion in its specified seed.** Take \(T=(p_{02},p_{03},p_{36},p_{37},p_{46})\), \(s=p_{07}\), and \(M=p_{05}^{a}p_{15}^{d}p_{25}^{b}\). At exponents \((J-d,Y,Z,-k,-J-k)\), put \(Q=a+b+d-J\) and \(G(i)=\binom di\binom{b+d-i}{J}\), with inadmissible terms zero. Ptolemy expansion gives the exact coefficient
\[
F_{Y,Z}(s)=\binom Qk\sum_r
 \binom kr s^r\,G(Y-a+J+r)\binom{J+k}{Z+Q-r}.
\]
This follows by substituting \(p_{35}=(1+p_{36})/p_{46}\), \(p_{06}=(p_{03}+s p_{36})/p_{37}\), \(p_{05}=(p_{03}+p_{06}p_{35})/p_{36}\), \(p_{25}=(p_{02}p_{35}+p_{05})/p_{03}\), and \(p_{15}=(p_{25}+p_{05})/p_{02}\). Direct expansion agreed on all 268,257 nonzero six-exponent coefficients for the 165 power triples through degree 8.

With \(Y\) fixed, the formula is a convolution in \(Z\) of gapless log-concave sequences. With \(Z\) fixed, it is a convolution in \(Y\) after reflecting the \(r\)-weight; \(G\) itself is gapless and log-concave. The other three directions are forced. Even the **finite** glue at \(p_{07}\) merely inserts \(\binom D{K-r}\) into the summand, preserving both convolution arguments. Thus the recorded triple \((171704,201616,171704)\) at \(a=b=1,d=6,s=1\) is not a near miss that tilting can turn into a failure: neither increasing \(d\) nor choosing a more extreme positive weight works in this seed.
