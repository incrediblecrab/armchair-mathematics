REPORT:
No counterexample was found. **Every coordinate slice of every cluster monomial has interval support in types \(A_4,A_5,A_6\), in every initial cluster.** The exact Markov-basis computation covers arbitrary nonnegative factor powers, not just products below a degree cutoff.

| Type | Initial triangulations modulo dihedral symmetry | Ordered pairs of polygon-labeled triangulations covered | Moves with score jump \(0 / 1 / {\geq}2\) |
|---|---:|---:|---:|
| \(A_4\) | 4 of 4 | \(42^2\) | \(648 / 239 / 0\) |
| \(A_5\) | 12 of 12 | \(132^2\) | \(15{,}884 / 1{,}146 / 2\) |
| \(A_6\) | 27 of 27 | \(429^2\) | \(109{,}431 / 40{,}861 / 0\) |

The move counts are for the symmetry-reduced computations. Both long jumps in \(A_5\) had size two; exact Ptolemy expansion gave the full slice \((1,2,1)\) in both cases. The all-powers conclusion follows because the toric Markov moves connect every fiber with fixed factor powers and off-axis exponents. Multiplying an interval of attainable scores by a common term translates the interval. Thus a path from the minimum to the maximum score cannot skip an integer.

**A mixed-product near miss** occurred in \(A_7\). In the decagon take the ordered initial seed
\[
(a,b,c,d,e,s,f)=(p_{02},p_{03},p_{08},p_{35},p_{37},p_{38},p_{57})
\]
and the compatible product \(M=p_{14}p_{69}\). A degree-two Markov move jumps from \(s\)-exponent \(-1\) to \(1\), but the complete fixed-exponent slice is
\[
[a^{-1}b^1c^{-1}d^{-1}e^{-1}f^0]\,M
=\frac{(1+s)^2}{s}=s^{-1}+2+s.
\]
The move skips the middle score; the **fiber does not**.

The branched-seed tests also certified all directions for two \(A_7\) arm configurations with 371 compatible quadruples each. In \(A_8\), take the initial diagonals \((04,47,07,02,24,46,79,09)\) and allow factors joining distinct sets among \(\{1,2,3\},\{5,6\},\{8,9,10\}\). All **1,071 compatible quadruples**, and all smaller compatible families, are gap-free in all eight directions for arbitrary powers. Replacing \(24,09\) by \(03,(7,10)\) certified seven directions for the same pool; direction \(46\) remained unfinished.

The gap hypothesis is ruled out through rank six and looks unpromising in the higher-rank cases tested. **This does not settle Conjecture 1.1(1):** interval support alone implies neither log-concavity nor unimodality.
