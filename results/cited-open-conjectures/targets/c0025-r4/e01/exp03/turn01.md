REPORT:

**No counterexample occurs in this family.** For \(\operatorname{Sp}(8,2)\) acting on the 136 plus-type quadratic refinements, the exact count is
\[
\delta=\frac{15\,324\,685\,920}{47\,377\,612\,800}
      =\frac{3\,547\,381}{10\,967\,040},
\qquad 325A-89B=176\,832\,265>0.
\]
This is a slight decrease from the \(\operatorname{Sp}(6,2)\) control, \(3355/10368\). Moreover, a uniform bound below rules out a counterexample at **every** higher rank, without extrapolating from those two values.

**Exact class certificate.** Fix the minus form \(Q(x,y)=\sum_{i=1}^n x_i y_i+x_n+y_n\), with polar form \(B\), and put \(H=O(Q)\). Every symplectic \(h\) fixes some refinement: the linear functional \(Q\circ h-Q\) vanishes on \(E=\ker(h-I)\), so it factors through \(h-I\). Once \(h\) fixes \(Q\), its fixed refinements are \(Q+B(v,-)\) for \(v\in E\); their Arf invariants differ from that of \(Q\) by \(Q(v)\). Thus an \(H\)-class contributes precisely when \(Q|_E=0\), and its contribution is \(1/(2^{\dim E}|C_H(h)|)\).

Here are all contributing classes at \(n=4\). The sign is the type on the unipotent summand. Off that summand the entries are elementary divisors: \(f=x^2+x+1\), \(p=x^4+x^3+x^2+x+1\), \(r=x^3+x+1\), and \(r^*=x^3+x^2+1\). Semicolons separate classes in the same row.

| Unipotent blocks | Remaining elementary divisors | \(\dim E\) | \(\lvert C_H(h)\rvert\) | Invariant forms \(N_T\) |
|---|---|---:|---:|---:|
| None | Either degree-8 factor of \(\Phi_{17}\) | 0 | 17 each | 15 each |
| None | \(f,r,r^*\) | 0 | 21 | 7 |
| None | \(p,f^2\); \(p,f,f\) | 0 | 30; 90 | 6; 30 |
| \((4)^+\) | \(p\) | 1 | 20 | 6 |
| \((4)^-\) | \(f^2\); \(f,f\) | 1 | 24; 72 | 4; 20 |
| \((2,2)^+\) | \(p\) | 2 | 60 | 24 |
| \((6)^+\) | \(f\) | 1 | 24 | 4 |
| \((3,3)^+\) | \(f\) | 2 | 96 | 48 |
| \((8)^-\) | None | 1 | 16 | 8 |
| \((4,4)^-\) | None | 2 | 128 | 192 |
| \((4,2,2)^-\) | None | 3 | 768 | 256 |

The last column gives a way to reproduce the sum without orthogonal-group class tables. For each invertible rational canonical matrix \(T\), form \(E=\ker(T-I)\). Skip it if \(\dim E>n-1\) or \(E\not\subseteq\operatorname{im}(T-I)\): a totally singular \(E\) must satisfy both restrictions. Solve \(q\circ T=q\) over \(\mathbb F_2\) in the coefficients of \(q=\sum a_i z_i+\sum_{i<j}b_{ij}z_i z_j\); testing basis vectors and their pairwise sums suffices. \(N_T\) counts solutions with nonsingular polar form, exactly \(2^{2n-1}-2^{n-1}\) zeros, and \(q|_E=0\). By orbit–stabilizer the contribution is \(N_T/(2^{\dim E}|C_{\rm GL}(T)|)\). Grouping contributions by unipotent dimension \(0,4,6,8\) gives
\[
\delta_4=\frac{1123}{5355}+\frac{41}{720}+\frac{3}{128}+\frac{205}{6144}.
\]
The same calculation at \(n=3\) gives \(\delta_3=17/81+7/144+25/384=3355/10368\).

**Why higher ranks cannot cross the bound.** For \(n\ge4\), take \(h\) uniformly in \(H\), and write \(k=\dim E\), \(X=2^k\). The parity of \(k\) is the Dickson invariant. Every pointwise stabilizer of at most three vectors contains an odd orthogonal transvection: their common perpendicular contains a nonsingular vector. Consequently, on either parity half of \(H\), the mean number of fixed tuples of a given kind still equals the number of orbits on those tuples.

For \(j\le3\), Witt’s lemma gives \(2^{j(j+1)/2}\) orbits on ordered independent \(j\)-tuples, one per restricted quadratic form; all occur since \(Q\) contains three hyperbolic planes. Expanding the fixed independent-tuple counts gives \(\mathbb E X=3,\ \mathbb E X^2=15,\ \mathbb E X^3=135\) on either half. On the even half \(X\in\{1,4,16,64,\ldots\}\), so
\[
\Pr(k=0\mid k\text{ even})
\ge \mathbb E\!\left[\frac{(4-X)(16-X)(64-X)}{3\cdot15\cdot63}\,\middle|\,k\text{ even}\right]
=\frac{1189}{2835}.
\]
On the odd half let \(S\) count nonzero singular fixed vectors. Orbit counting gives \(\mathbb E S=1\) and \(\mathbb E[S(X-2)]=4\): for an independent pair \((u,v)\) with \(Q(u)=0\), the four orbits are specified by \(Q(v),B(u,v)\). Since \(X-2\ge6\) when \(k\ge3\), the probability of a singular fixed line with \(k=1\) is at least \(1-4/6=1/3\) on this half.

Keeping only \(k=0\) and these singular \(k=1\) terms in the exact class sum therefore gives
\[
\boxed{\displaystyle
\delta_n\ge \frac12\frac{1189}{2835}+\frac12\frac12\frac13
=\frac{3323}{11340}>\frac{89}{325}\qquad(n\ge4).}
\]
This eliminates the proposed symplectic action as a source of counterexamples; it does not settle Question 2.24 for other actions.
