REPORT:

**No counterexample.** For every prime power \(q\ge 8\), every core retaining between \(2/5\) and \(3/5\) of the points of \(\mathrm{PG}(4,q)\), and **all** \(m,n\ge0\), the two-plane perturbation has four distinct negative dual Chow zeros. For a core whose size is the nearest integer to half the points, the certificate also covers \(q=7\). This rules out the proposed growing-\(q\) crossover, even when the core avoids both supporting planes.

I used \(P=\langle e_1,e_2,e_3\rangle\) and \(Q=\langle e_3,e_4,e_5\rangle\), with independent indeterminates for each added point’s coordinates. From the flat flags, Theorem 4.9 gives \(\Gamma(z)=A+Bz+Cz^2\), where
\[
(A,B,C)=(\beta_{1234},\,\beta_{234}+\beta_{134}+\beta_{124},\,\beta_{24}).
\]
The certificate bounds \(D=B^2-4AC\), not the discriminant of an averaged polynomial.

Before a flag contains an entire supporting plane, it distinguishes at most two labels on that plane. I grouped flags by those labels, treating \(0,1,2,\ge3\) added points separately wherever the old trace might not span the plane. This gives 25 coefficients of \(D\) in the basis \(\binom mi\binom nj\), \(0\le i,j\le4\). To bound them for **every** core of a given size, I counted rational subspace flags by Gaussian binomials and bounded how many fail to be spanned by their retained points, using the exact point-count variance bound. The resulting integer or rational lower bounds were positive coefficientwise:

| Core density | Certified field sizes | Exact certificate detail |
|---|---|---|
| \([2/5,3/5]\) | Every prime power \(8\le q<512\) | At \(q=8\), every coefficient is at least \(3636\); the constant is at least \(1\,790\,261\,366\,372\,404\). |
| Nearest half | Also \(q=7\) | Every coefficient is at least \(3636\); the constant is at least \(2\,045\,222\,870\,694\,440\). |
| \([2/5,3/5]\) | Every prime power \(q\ge512\) | After dividing each coefficient by its leading power of \(q\), every lower bound is at least \(580068/10^6\). |

As a directly rebuildable small case, take \(q=2\), retain the rational points satisfying \(x_4x_5=0\), and add \(m=n=2\). The exact result is \(\Gamma(z)=2949+23754z+8910z^2\), with \(D=459150156\). Here and throughout the certified range, the two negative \(\Gamma\)-roots each lift to two negative reciprocal roots of \(H^*\).

**Assessment:** the crossover hypothesis is dead in the stated density range. The bounds leave arbitrary nearest-half cores at \(q=2,3,4,5\) unresolved; those are failures of the bound, not candidate counterexamples. Conjecture 7.3 for general matroids remains undecided.
