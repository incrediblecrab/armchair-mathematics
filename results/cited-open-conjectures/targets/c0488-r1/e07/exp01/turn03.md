REPORT:

**All 32 threshold minima match \(81-H'_{k+1}(3,4)\).** Two independent integer implementations gave the same result, minimizing over tail sum **at least** \(k\). No surviving vector gives a counterexample target. Together with the grid witnesses, this gives a computer-assisted verification of Conjecture 1.2 for \((d,m)=(3,4)\), not for general \(d,m\).

For \(k=0,\ldots,31\), the minimum surviving lengths were:
```text
 0, 18, 24, 26, 27, 36, 42, 44, 45, 48, 50, 51, 52, 53, 54, 60,
62, 63, 66, 68, 69, 70, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81
```
I independently obtained the same list by sorting the 32 elements of \(\Omega'(3,4)\) in descending lexicographic order and subtracting \(27\alpha_1+9\alpha_2+3\alpha_3+\alpha_4\) from 81. In the ternary exponent box, the first \(k\) grid omissions generated an up-set of exactly the listed size; reflecting it gave a surviving link vector with tail exactly \(k\) in every case.

**Why the pruning preserves realizable vectors.** For a type with \(v\) variables and \(q\) regular quadrics, the complete-intersection bound is \(U(z)=(1+z)^q(1+z+z^2)^{v-q}\). Perfect pairing makes \(U_i-h_{2v-q-i}\) another quotient vector of that type. Killing \(j\) independent linears leaves quadratic height at least \(q-j\); the degree-three system remains base-point free and can complete the remaining regular quadrics.

Strict Macaulay growth applies **from degree 2**, even if the ideal has generators above degree 3. If \(h_{i+1}=h_i^{\langle i\rangle}\) for \(i\ge2\) and \(h_i>0\), truncate the ideal through degree \(i\). Macaulay’s bound forces the truncation still to agree with the original ideal in degree \(i+1\). It therefore contains the complete intersection, including its cubics even when \(i=2\). Its quotient is Artinian, whereas Gotzmann persistence would keep its Hilbert function positive indefinitely.

For \(f g\in I\), let \(b,c\) be the quotient and colon vectors for \(f\), and \(e,g'\) those for \(g\). Multiplication gives
\[
h=b+z^{\deg f}c=e+z^{\deg g}g'.
\]
The cross-checks are \(c\le e\) and \(g'\le b\), degree by degree: \(I+(g)\subseteq I:f\) and \(I+(f)\subseteq I:g\). Both colons also contain \(I\). A product is forced when the codimension of the linear system is at most the dimension of the product locus: \(2v-2\) for two linears, \(v+\binom{v+1}{2}-2\) for a linear times a quadric. These dimensions follow from finite factorization fibers. If \(p\ge2\) independent quadrics admit no coprime pair, they share a linear factor: the factor-divisibility subspaces of one fixed quadric cannot cover the quadratic system unless one contains it. The colon by that factor then kills \(p\) independent linear cofactors. Thus each required split has actual quotient and colon witnesses, and iterating the tests preserves them.

**Count audit.** The weaker sieve reproduced the logged **1,716** survivors. Requiring both factor orders also when a common factor forces a product without the dimension test left **1,712**, with no change to any minimum. All 1,582 explicit lex-layer monomial controls survived. At length 41 and tail at least 6, the 12 candidates before product tests fell to zero; none survived at length 35 and tail at least 5 either.

Finally, for the reduced base set \(Z\), linkage gives \(|Z|=81-L\) and \(\dim I(Z)_3=4+t\). Hence \(t\ge r-4\), not necessarily \(t=r-4\). The computed minima therefore give exactly the required upper bounds, including the empty-locus endpoint.
