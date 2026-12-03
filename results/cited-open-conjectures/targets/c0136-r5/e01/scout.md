**The proposed downward counterexample at \((g,p)=(15,11)\) is ruled out: \(\nu_{11}(D_{15})=3\).** An exact certificate comes from the Liu–Xu four-point recursion. It needs only 16 genus steps, not all 53,174 partitions. I do not have a counterexample to the conjecture. For the other two hypotheses, DVV rules out 35 of the 120 profiles in advance, and KdV gives precise valuation thresholds for the repeated-insertion test.

**Genus 15: a four-point certificate.** Take the explicit sum over ordered exponents
\[
S=\sum_{\substack{d_1+\cdots+d_4=46\\d_i\ge0}}
   \langle\tau_{d_1}\tau_{d_2}\tau_{d_3}\tau_{d_4}\rangle_{15}.
\]
The certificate is **\(11^3S\equiv7\pmod{11}\)**. Allowing \(d_i=0,1\) does not weaken it: the string and dilaton equations express every such term as an integer linear combination of admissible integrals. Thus \(D_{15}S\) is an integer, and the residue forces \(11^3\mid D_{15}\). The Minkowski upper bound given in the question supplies the reverse inequality on the valuation.

Here is the calculation. Write \(B_j,C_j,E_j\) for the genus-\(j\) **normalized** Liu–Xu two-, three-, and four-point functions evaluated with every variable equal to 1. Their recursion specializes to
\[
 B_j=\frac{j!}{2(2j+1)!},\qquad
 (j+1)C_j=2B_j+C_{j-1},\qquad
 (2j+3)E_j=9C_j+12\sum_{i=0}^j B_iB_{j-i}+5E_{j-1},
\]
with \(C_{-1}=E_{-1}=0\). The coefficients \(9\) and \(12\) are the contributions from splits of type \(1+3\) and \(2+2\), respectively. Iteration gives
\[
 11^2(E_{10},E_{11},E_{12},E_{13},E_{14})
 \equiv(1,7,0,7,1)\pmod{11}.
\]
At \(j=15\), \(11^2C_{15}\equiv10\) and \(11^2\sum_iB_iB_{15-i}\equiv3\), so
\[
 11^3E_{15}\equiv(9\cdot10+12\cdot3+5\cdot1)/3
 \equiv7\pmod{11}.
\]
Undoing the normalization gives \(S=\sum_{j=0}^{15}E_j/[6^{15-j}(15-j)!]\). No lower term changes the residue: the same recursion gives \(11^2E_j\) integral at 11 for \(j<15\), and \(11E_j\) integral at 11 for \(j\le4\), precisely where the factorial costs another factor of 11.

**Genus 21: prune the DVV search.** A useful normalization leaves one distinguished marking \(*\) **unweighted**. For odd \(p\),
\[
 N=24^g g!\prod_{i\ne *}(2a_i+1)!!\,
       \Big\langle\prod_i\tau_{a_i}\Big\rangle_g
 \quad\text{is \(p\)-integral}.
\]
This follows directly by applying DVV at a nondistinguished marking. Merging into \(*\) leaves an integer double-factorial ratio; the genus-lowering coefficient after normalization is \(12g\); and a separating term carries \(\tfrac12\binom gh\), with the branch not containing \(*\) fully weighted. The one-point formula supplies the base case.

Distinguish the large final exponent. If \(r\) of the seven small exponents are at least 3, the normalizing factor has 7-valuation **\(3+r\)**. Hence any profile with at least three 2s has denominator exponent at most 7. That excludes 35 profiles and leaves 85. For the proposed starting tuple \((3,3,3,3,3,3,3,47)\), the normalizing valuation is 10, so **computing \(N\bmod343\) suffices**: a nonzero multiple of 49 certifies denominator exponent exactly 8. I have not established that residue.

**Repeated \(\tau_5\): use the Witten–Kontsevich KdV specialization, retaining \(x\) until after differentiation.** In the proposed string equation, \([t^j\hbar^{2h}]u\) is a scalar times \(x^{1+4j-3h}\) when nonzero. Thus only one scalar per \((j,h)\) is needed; setting \(x=0\) earlier would discard derivative contributions. If \(c_m\) is the stated raw coefficient of \(R_6[u]\) at \(x=0\), restoring \((m-1)!/m\) adds respectively **\(0,2,8\)** to its 5-valuation at \(m=10,25,37\). The exact counterexample tests on the raw coefficients are therefore \(\nu_5(c_m)<-7,-19,-33\), respectively. The leading \(u^5/120\) term alone decides none of them.
