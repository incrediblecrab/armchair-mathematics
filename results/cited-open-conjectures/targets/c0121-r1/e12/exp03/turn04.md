REPORT:

**No counterexample among the four proposed \(A_{12}\) monomials.** In the specified seed, all **4,805,678 nonempty coordinate slices** had interval support, and all **412,692 midpoint inequalities** with positive neighbors passed. Thus every slice was both log-concave and unimodal.

Let \(X=p(1,8)\) and \(Y=p(1,3)\). I expanded each factor by Ptolemy with boundary edges equal to \(1\), multiplied in two sparse halves, and summed all complementary pairs of exponents without a parity restriction. For \(L=a_{q-1},D=a_q,R=a_{q+1}\), the exact results were:

| Monomial | Nonempty slices, all 12 directions | Tests with \(LR>0\) | Minimum \(D^2/(LR)\) | Tests in parity-changing directions | Minimum there |
|---|---:|---:|---:|---:|---:|
| \(H\) | 169,326 | 7,524 | \(4\) | 0 | — |
| \(HX\) | 766,595 | 54,043 | \(3\) | 4 | \(2304\) |
| \(HX^2\) | 2,357,265 | 217,167 | \(9/4\) | 54 | \(5929/4\) |
| \(HXY\) | 1,512,492 | 133,958 | \(3\) | 22 | \(2704/3\) |

**The parity filter hid a peak, not a deficit.** The weakest of the 80 parity-changing triples occurs for \(HXY\) in direction \((12,14)\). Order the seed by the stated rotations \(0,5,10\), keeping the four diagonals in their stated order within each rotation. At exponent vector
\[
(1,-2,-1,-2,\;-1,-1,0,-2,\;0,-1,-1,q),
\]
the full row is **\((3,208,16)\)** at \(q=-2,-1,0\), and zero elsewhere. Relative to the lexicographically least \(B^{-1}u\) in each factor, exactly one odd factor choice contributes \(176\) to the midpoint and exactly three contribute \(32\). Thus the unrestricted ratio is \(208^2/(3\cdot16)=2704/3\).

For \(H\) itself, no parity-changing row even has three occupied positions. For the other three monomials, every apparent parity gap is repaired. This rules out the proposed mechanism for these four objects in this seed, not for arbitrary cluster monomials or seeds.
