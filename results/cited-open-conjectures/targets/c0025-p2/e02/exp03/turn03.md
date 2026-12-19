REPORT:
No counterexample occurs in this family. For \(\operatorname{PSU}_n(q)\) acting on nondegenerate Hermitian lines, the derangement proportion is **at least \(1/3\)**, exceeding \(89/325\) by at least \(58/975\). The constant \(1/3\) is sharp as an infimum for this family. This does not settle Question 2.24 for other actions.

The four requested computations gave the following exact counts. Here \(D\) counts derangements in \(\operatorname{SU}_n(q)\); quotienting by scalar matrices leaves the proportion unchanged.

| \((n,q)\) | Action degree | \(D\) | \(\lvert\operatorname{SU}_n(q)\rvert\) | \(\delta\) |
|---|---:|---:|---:|---:|
| \((6,2)\) | 672 | 12,579,045,336 | 27,590,492,160 | \(1764737/3870720\) |
| \((9,2)\) | 43,776 | 431,122,591,244,359,394,933,760 | 976,419,878,163,325,334,323,200 | \(6794450988656011/15388284309995520\) |
| \((4,3)\) | 540 | 6,117,216 | 13,063,680 | \(9103/19440\) |
| \((6,3)\) | 44,226 | 19,664,982,325,426,176 | 45,674,944,864,174,080 | \(5830019521/13541116680\) |

In each case the determinant-one class sizes summed to the displayed group order. An independent coefficient computation reproduced all four results. Across 147 simple cases tested, the smallest value was \(20721/61696\) at \((3,16)\).

**Why the bound holds beyond the finite search.** Write \(h=q+1\). For a norm-one eigenvalue, its eigenspace has Hermitian rank equal to the number of size-one Jordan blocks: its radical is the intersection of the eigenspace with the image of \(g-\lambda I\). Thus a derangement has no size-one block at any of the \(h\) norm-one eigenvalues.

Let \(A(u)\) be the unrestricted local unitary class series for one such eigenvalue, weighted by reciprocal centralizer order, and \(B(u)\) the same series with size-one blocks forbidden. The unitary cycle index gives
\[
 A(u)=\exp\!\left(\sum_{j\ge1}\frac{u^j}{j(q^j-(-1)^j)}\right).
\]
The key comparison is that \(B(u)\) dominates \(C(u)=A(u)e^{-u/h}\) coefficient by coefficient. Both start with \(1+0u\). For \(k\ge2\), the single block \((k)\) contributes \(1/(hq^{k-1})\) to \(B_k\). To bound \(C_k\), put \(d_k=q^k C_k\) and \(b_j=(1-(-q)^{-j})^{-1}\). Logarithmic differentiation gives
\[
 k d_k=\sum_{j=2}^k b_jd_{k-j},\qquad d_0=1,\quad d_1=0.
\]
For \(j\ge2\), \(b_j\le4/3\), and \(\sum_{j\ge2}\max(b_j-1,0)\le\sum_{j\ge2}2^{1-j}=1\). Hence \(d_2\le2/3\); inductively, for \(k\ge3\),
\[
 k d_k\le \tfrac43+\tfrac23\sum_{j=2}^{k-2}b_j
 \le \tfrac43+\tfrac23(k-2)=\tfrac23 k.
\]
Since \(2/3\le q/h\), this proves \(C_k\le1/(hq^{k-1})\le B_k\).

**The comparison preserves the determinant condition.** Track determinant by \(z\), with \(z^h=1\), and put \(P=h^{-1}\sum_{t=0}^{h-1}z^t\). The unrestricted class series is \(1-P+P/(1-u)\), since determinants are uniform in each positive dimension. Replacing each \(A(uz^t)\) by \(C(uz^t)\), rather than by the larger \(B(uz^t)\), gives a coefficientwise lower bound for derangements. All other class factors have nonnegative coefficients. The replacement multiplies the series by \(e^{-uP}\), so, using \(P^2=P\), the result is
\[
 1-P+P\frac{e^{-u}}{1-u}.
\]
Taking the determinant-one coefficient and normalizing by \(\lvert\operatorname{SU}_n(q)\rvert\) therefore gives
\[
 \delta\ \ge\ [u^n]\frac{e^{-u}}{1-u}
 =\sum_{j=0}^n\frac{(-1)^j}{j!}\ \ge\ \frac13\qquad(n\ge2).
\]

Dimension three explains the observed approach to \(1/3\). Put \(T=q^2-q+1\) and \(s=\gcd(3,q+1)\). The only derangements are irreducible elements and scalar multiples of a regular unipotent. The determinant-one irreducible torus has \(T-s\) nonscalar eigenvalues in orbits of length three; each of the \(s\) scalar regular-unipotent classes contributes \(1/q^2\) to the proportion. Thus
\[
 \delta(\operatorname{PSU}_3(q))=\frac{T-s}{3T}+\frac{s}{q^2}\longrightarrow\frac13 .
\]
