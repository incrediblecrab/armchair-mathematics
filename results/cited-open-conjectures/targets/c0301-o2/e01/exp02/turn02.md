REPORT:
No counterexample at \(n=2,\ k=6\) through degree \(192\). For all 28 boundary triples, the Euler exponents repeated with period 16 across all twelve blocks: **0 mismatches in 4,928 comparisons** of \(e_r\) with \(e_{r+16}\). The 28 triples gave 16 distinct first-period profiles. All **5,376** extracted exponents also agreed with the explicit product in Conjecture 4.2.

The computation counted admissible arrays before using any theta factors. For adjacent outer pairs \((a,b),(c,d)\) and middle multiplicity \(u\), the largest path sum is \(u+\max(a,c)+\max(b,d)\); the path through size \(-1\) already sums to 6. Applying this bound in the backward transfer and discarding terms above degree 192 gives the exact coefficient prefix, from which the Euler exponents were extracted.

For \((k_0,k_1,k_2)=(2,2,2)\), the coefficients from degree 0 through 16 were
\[
(1,1,3,3,8,9,19,22,40,48,81,99,157,192,291,358,523),
\]
and \([q^{192}]F=31{,}112{,}569{,}777{,}858\). Each of the twelve exponent blocks was
\[
(1,2,0,2,1,2,1,0,1,2,1,2,0,2,1,0).
\]
This rules out a period failure in the tested range and supports the explicit formula there; it does not prove either conjecture beyond that range.
