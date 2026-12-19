**None of the proposed actions is a counterexample.** The two triality actions can be ruled out using just a few conjugacy classes. The \(A_9\)-coset action has \(\delta=96\,324\,991/174\,182\,400\), and the minimum for the unitary frame actions with \(4\le n\le12\) is \(31/80\), attained at \(n=4\). This leaves Question 2.24 open as far as these tests are concerned.

**1. Triality hexagon: use the ordinary character table and the two parabolic Levi factors.** The classical sources are the *Atlas of Finite Groups* (Conway, Curtis, Norton, Parker and Wilson, 1985) and Carter’s *Finite Groups of Lie Type* (1985). The useful table data, without relying on class-letter conventions, are an order-21 class with centralizer 21 and three order-9 classes with centralizer 54.

The degree-819 stabilizer is an extension of a 2-group by \(\mathrm{SL}_2(8)\). An element of order 21 would retain its order in this quotient, but the odd-order tori of \(\mathrm{SL}_2(8)\) have orders 7 and 9. The degree-2457 stabilizer, on the other hand, has order \(2^{12}\cdot 3\cdot 7\), so misses every order-9 class. Adding the order-13 contribution gives the separate certificates
\[
\delta_{819}\ \ge\ \frac3{13}+\frac1{21}=\frac{76}{273},
\qquad
\delta_{2457}\ \ge\ \frac3{13}+\frac3{54}=\frac{67}{234}.
\]
Both exceed \(89/325\); neither bound requires reconstructing the triangles.

**2. \(\Omega_8^+(2)/A_9\): use the deleted permutation module and ordinary \(S_9\) cycle counting.** There is a short way to enumerate the frames without a class fusion. Write \(x_i=\mathbf1+e_i\), and identify weight-four vectors by their supports. Besides \(X\), the frames have the following \(S_9\)-equivariant descriptions:

| Indexing datum | Members of the frame | Number of frames |
|---|---|---:|
| A triple \(T\) | \(x_i\) for \(i\in T\), and \(T\cup\{j\}\) for \(j\notin T\) | 84 |
| A partition \(\{i\},A,B\) of sizes \(1,4,4\) | \(x_i\), and \(\{i\}\) joined to each three-subset of either \(A\) or \(B\) | 315 |
| A cyclic partition \(A\to B\to C\to A\) into triples | \(A\cup\{b\}\) for \(b\in B\), and the two cyclic translates | 560 |

In each row the nine vectors are singular and pair to 1 under the polar form off the diagonal. Any eight form a basis, so a bijection from \(X\) to such a frame extends to an isometry. The \(O\)-orbit is also the \(\Omega\)-orbit: a coordinate transposition stabilizes \(X\) and has nonzero Dickson invariant. The constructions are distinct and \(1+84+315+560=960\), so they exhaust the orbit.

For reproducibility, in decreasing lexicographic order of the partitions of 9 of **even permutation sign**, the fixed-frame counts obtained by counting invariant indexing data are
\[
(3,1,4,2,1,5,4,2,8,24,12,12,72,16,96,960).
\]
Thus, with \(z_\lambda=\prod_j j^{m_j}m_j!\), the fixed-incidence formula gives
\[
\delta=1-\sum_{\lambda\ {\rm even}}\frac{2}{z_\lambda f_\lambda}
=\frac{96\,324\,991}{174\,182\,400}.
\]

**3. Unitary frames: use Wall’s unitary conjugacy and centralizer formulas.** The reference is G. E. Wall, *On the conjugacy classes in the unitary, symplectic and orthogonal groups* (1963). The useful indexing is by orbits of eigenvalues under \(\alpha\mapsto\alpha^{-2}\), with a Jordan partition for each orbit. A monomial cycle has polynomial \(t^\ell-z\); in particular, every Jordan block it produces has power-of-two size. The frame stabilizer realizes all determinants, so a determinant-one \(U\)-type is either entirely covered or entirely missed, and its proportion in \(SU\) is \(3/|C_U|\). Passing to \(PSU\) does not change the answer.

At \(n=4\) the missed types are exactly the degree-four eigenvalue orbit of order 5, and \(J_3(a)\oplus J_1(1)\) for \(a\in\mathbb F_4^\times\). Indeed, scalar-eigenvalue blocks of sizes 1, 2 and 4 can each be realized by one cycle, and each degree-three orbit is realized by a three-cycle. The four missed centralizers in \(U\) have orders \(15,36,36,144\). Hence
\[
\delta_4=3\left(\frac1{15}+\frac2{36}+\frac1{144}\right)=\frac{31}{80}.
\]

To certify the **minimum**, lower bounds suffice in all larger dimensions. A useful shortcut is a prime \(p>n\) with \(d=\operatorname{ord}_p(-2)>n/2\). An element with an eigenvalue of order divisible by \(p\) misses the monomial stabilizer. For the primes used below, \(p\) divides \(2^d-(-1)^d\) just once, so this event has exact proportion \((p-1)/(pd)\): count the eigenvalues in that cyclic torus and divide by their orbit length \(d\). The determinant restriction leaves this proportion unchanged, and events of distinct degrees greater than \(n/2\) are disjoint.

| \(n\) | Disjoint missed types or prime divisors | Lower bound for \(\delta_n\) |
|---|---|---:|
| 5 | 11; degree-four eigenvalue of order 15; \(J_3(a)\oplus J_2(1)\), \(a\ne1\) | \(2/11+2/15+1/12\) |
| 6 | 11; 7; degree-four orbit with a size-two Jordan block on the complement | \(2/11+1/7+1/10\) |
| 7 | 11; 43; degree-six eigenvalue of order 63 | \(2/11+6/43+2/21\) |
| 8–9 | 11, 43, 17 | \(2/11+6/43+2/17\) |
| 10–12 | 43, 17, 19, 31 | \(6/43+2/17+2/19+3/31\) |

For the less immediate entries: at \(n=5\), a monomial element with order divisible by 5 must be a single five-cycle, whose determinant-one condition forces \(z=1\); it cannot have an eigenvalue of order 15. The two missed order-15 types have centralizer 45, and the two displayed Jordan types have centralizer 72. At \(n=6\), a five-cycle leaves only a singleton, so cannot produce the size-two block; the three missed types have centralizer 90. At \(n=7\), an order-63 eigenvalue would require \(21\mid\ell\), and its contribution is \(\varphi(63)/(6\cdot63)=2/21\). Every row is strictly above \(31/80\).
