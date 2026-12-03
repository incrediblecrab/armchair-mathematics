REPORT:

**No counterexample: the entire proposed \(C_{12}\) code-glued box family is ruled out.** In this family, polynomiality alone implies that \(\varphi[1]\) is a permutation representation. This leaves Stapledon’s conjecture for other polytopes unresolved.

The exact search in dimensions \(d\le 6\), with cycle lengths of the box sides \(L_i\in\{1,2\}\), covered 7 signed cycle types and 1,874 choices of action, code, and lengths. None had a negative orbit count. Exactly 1,335 had polynomial \(\varphi[t]\), and all 1,335 passed the degreewise Fourier effectiveness test. Five choices had nonintegral orbit counts; all five were nonpolynomial.

**Why larger boxes cannot change the result.** Write \(J=(1,2,3,4,6,12)\). For \(j\in J\), let \(p_j\) be the number of positive cycles of \(A^j\), and define
\[
B_j=p_j!\prod_{\text{positive cycles }D}|D|
             \prod_{\text{negative cycles }D}2.
\]
Let \(N_{jr}\) count the compatible codewords at dilation parity \(r\), as in the hypothesis. Taking the leading coefficient of the fixed-point count on each parity and multiplying by the determinant gives exactly
\[
F_j=\varphi[1](g^j)
=B_j\left(\prod_{\text{positive cycles }D} L_D\right)
       \frac{N_{j0}+N_{j1}}2.
\]
It suffices to show each factor is a nonnegative linear combination of the functions \([s\mid j]\): the coefficient of \([s\mid j]\) in \(F_j\) is then the nonnegative Möbius mass \(s\,a_s\), where \(a_s\) is the forced number of size-\(s\) orbits. Products preserve this property because the indicators multiply by taking the least common multiple.

- **Code factor.** For a fixed word and parity on one original cycle, compatibility first requires the word’s rotational period to divide \(j\). On a negative cycle of length \(m\), if any bit differs from \(rL\bmod 2\), it also requires \(j/\gcd(m,j)\) to be even, equivalently \(2^{1+v_2(m)}\mid j\). Thus compatibility is a single divisibility indicator. The computation checked all 8,536 single-cycle word/parity cases. Intersecting these conditions across cycles works even when the code does not split.
- **Length factor.** On each original cycle, the number of positive cycles of its \(j\)-th power equals the number of eigenvalues whose orders divide \(j\), counted with multiplicity. Each such eigenvalue of order \(s\) therefore contributes a factor \(1+(L-1)[s\mid j]\). This covers all positive integer lengths. If a lattice box has a nonintegral side length on an axis, its edge vector forces that axis’s unit word into the code; doubling the coordinates on that cycle splits off those axes and reduces to integer lengths.
- **Factor \(B_j\).** Concatenating two signed cycle types multiplies their \(B_j\)'s with the extra factor \(\binom{p_j+q_j}{p_j}=\sum_h\binom{p_j}{h}\binom{q_j}{h}\). Each \(\binom{p_j}{h}\) counts eigenvalue subsets whose orders all divide \(j\), so this extra factor also has nonnegative Möbius masses.

That last product rule reduces the remaining computation to a finite certificate. Using signed integers for cycles, every order-12 type contains a witness from
\[
\{(12),(-6)\}\ \cup\ \bigl(\{4,-2\}\times\{3,6,-3\}\bigr).
\]
Keep the witness and remove packets: any positive singleton cycle, one \(-6\), four \(-1\)'s, two \(-2\)'s, or two \(-3\)'s. This leaves 128 cores: the eight witnesses with \(0\)–\(3\) extra \(-1\)'s and \(0\)–\(1\) each of \(-2,-3\). Computing \(\sum_{i\mid j}\mu(j/i)B_i\) in the order \(J\) gave coordinatewise minima **\((2,0,6,6,0,90)\)** over the cores and **\((1,0,0,0,0,0)\)** over the ten packet types. Thus every orbit mass is nonnegative in every dimension.

Finally, when \(\varphi[t]\) is polynomial, \(F\) is an integer-valued virtual character. For a cyclic group its irreducible multiplicities are constant on characters of each order. A size-\(s\) orbit contains each character of order dividing \(s\) exactly once, so divisor inversion makes the orbit counts \(a_s\) **integers** as well. Hence they specify an actual permutation representation, not merely a rational combination of them.
