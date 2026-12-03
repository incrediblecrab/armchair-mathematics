REPORT:

**No counterexample occurs in the projective-point actions of \(\mathrm{PSL}_d(q)\).** Their exact minimum over simple parameters is \(2/7\), attained only at \((d,q)=(3,2)\) and \((3,4)\). This exceeds \(89/325\) by \(27/2275\). The family is ruled out; Question 2.24 remains open in general.

The exact rational computation covered 1,362 simple parameter pairs: \(2\le d\le32\) and every prime power \(q\le128\). At both minimizers, direct matrix enumeration independently counted determinant-one matrices \(A\) satisfying \(\det(A-\lambda I)\ne0\) for every \(\lambda\in\mathbb F_q^\times\). This is exactly the no-fixed-projective-point condition. Dividing by the scalar center gave:

| Group | Projective points | Derangements | Group order |
|---|---:|---:|---:|
| \(\mathrm{PSL}_3(2)\) | 7 | 48 | 168 |
| \(\mathrm{PSL}_3(4)\) | 21 | 5,760 | 20,160 |

The determinant condition matters: omitting it at \((3,4)\) gives \(20/63\), not \(2/7\).

**Certificate beyond the finite search.** For \(d=2,3\), having no eigenline is equivalent to having irreducible characteristic polynomial. The norm-one subgroup of \(\mathbb F_{q^d}^{\times}\) has order \(t=(q^d-1)/(q-1)\). Exactly \(\gcd(d,q-1)\) of its elements are scalars; the rest give Frobenius orbits of size \(d\), each corresponding to a class with centralizer of order \(t\) in \(\mathrm{SL}_d(q)\). Thus
\[
\delta=\frac{1-\gcd(d,q-1)/t}{d}.
\]
This gives at least \(1/3\) for simple \(d=2\) parameters, and at least \(2/7\) for \(d=3\), with precisely the two equalities above.

For \(d\ge4\), put \(e_\lambda=\dim\ker(A-\lambda I)\) and \(P_A(z)=\prod_{\lambda\in\mathbb F_q^\times}\prod_{i=0}^{e_\lambda-1}(1-q^iz)\). For a derangement \(P_A=1\). Otherwise \(P_A=(1-z)R_A\), so its truncation through degree three, evaluated at \(1\), equals \([z^3]R_A\le0\), strictly negative at the identity. Its average is therefore a **strict** lower bound for \(\delta\). Since \(\mathrm{SL}_d(q)\) is transitive on ordered independent \(K\)-frames for \(K\le3<d\), the subspace Möbius sum gives this average exactly as
\[
\frac{q(q+1)}{3(q^2+q+1)}
=\frac27+\frac{(q-2)(q+3)}{21(q^2+q+1)}\ge\frac27.
\]

Neither growth direction produces a violation. At fixed \(d\), as \(q\) grows, the proportion tends to \(\sum_{k=0}^d(-1)^k/k!\). At fixed \(q\), as \(d\) grows, it tends to \(L_q=\bigl(\prod_{i\ge1}(1-q^{-i})\bigr)^{q-1}\). These limits increase strictly with \(q\), since \(\log L_q=-\sum_{k\ge1}1/[k(1+q+\cdots+q^{k-1})]\). Even the smallest satisfies the rational enclosure \(0.288788095086<L_2<0.288788095087\).
