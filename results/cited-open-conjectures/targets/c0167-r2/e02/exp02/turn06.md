REPORT:

**No counterexample exists in the proposed family.** For every feasible overlap and every \(t\ge1\), with either independent or clique hubs, the exact computation gives
\[
R\ \ge\ \frac{m}{\lambda_1}\ >\ \lambda_2+1.
\]
Thus varying the shared neighbors while holding \(\lambda_2\) fixed cannot refute #643. This does not settle the conjecture for other graphs.

**Spectral comparison.** Let \(\eta=0\) for independent hubs and \(\eta=1\) for clique hubs. Write
\[
s=|U\triangle V|,\quad c=|U\cap V|,\quad r=a-b,\quad
h=s+2c,\quad q=s+4c,\quad p=k-1,\quad j=\eta(2t-1),\quad K=k-1+\eta.
\]
Counting edges gives \(m=kp+2th+tj\). Under side-swap symmetry, the even and odd blocks of \(A+I\) on hub-group-constant vectors each have the all-ones matrix \(J_k\) as a principal submatrix. Hence each has at most one eigenvalue above \(k\); the remaining hub-difference modes have eigenvalues at most \(1\). The Perron root is even. The odd block gives \(x=\lambda_2+1\) as the unique root above \(k\) of
\[
f(x)=(x-k)[x(x-1+\eta)-ts]-tr^2.
\]
In particular, \(c\) does not enter this equation. Let \(d>0\) solve \(d(K+d)=ts\). Then
\[
f(k)=-tr^2<0,\qquad f(k+d)=t(ks-r^2)>0.
\]
The last inequality is strict: \(r\le s\le k\), and if \(s=k\) then \(c=0\) and \(b\ge1\) force \(r<s\). Thus **\(\lambda_2+1<k+d\)**.

**Exact certificate for \(m\ge\lambda_1(k+d)\).** The even block gives \(\lambda_1\) as the unique root above \(p\) of
\[
g(y)=(y-p)[(y+1)(y-j)-tq]-th^2.
\]
Since \(g(p)<0\), it suffices to certify \(y=m/(k+d)>p\) and \(g(y)\ge0\).

The following polynomial expansion specifies the certificate reproducibly. Put \(k=s+c+w\). For \(c=0\) substitute \(s=u+3\); for \(c>0\) substitute \(s=u+1,\ c=v+1\). Set
\[
D=K+1,\quad N=1+z,\quad d=sN/D,\quad t=d(K+d)/s,\quad
Y=D^{1+2\eta}(kD+sN).
\]
Every feasible tuple is covered by nonnegative \(u,v,w,z\): in particular \(s\le D\) gives \((s/D)(K+s/D)\le s\le ts\), so \(z=dD/s-1\ge0\).

After cancellation, expand the two polynomials
\[
B=\frac{Y}{N}(y-p),\qquad
G=(w+z)^{2\eta}\frac{Y^3}{N}\,g(y),\qquad y=\frac{m}{k+d}.
\]
The exact integer-coefficient counts were:

| Hubs | Overlap | Nonzero terms in \(B\) | Nonzero terms in \(G\) | Negative coefficients in either |
|---|---:|---:|---:|---:|
| Independent | \(c=0\) | 12 | 240 | 0 |
| Independent | \(c>0\) | 24 | 1,091 | 0 |
| Clique | \(c=0\) | 47 | 1,364 | 0 |
| Clique | \(c>0\) | 109 | 7,808 | 0 |

In all four cases \(B\) has positive constant term. Hence \(y>p\) and \(g(y)\ge0\), including \(w=z=0\) by continuity. This proves \(m/\lambda_1\ge k+d\); the paper’s Theorem 2 gives \(R\ge m/\lambda_1\).

**Near-equality trend.** Take \(t=1\), \(U=\{1,\ldots,k\}\), \(V=\{1\}\). Then \(R-\lambda_2-1\sim 2/k\) for independent hubs and \(\sim 3/k\) for clique hubs. Indeed, \(f(k+1)\) is respectively \(2k\) and \(3k+1\), with \(f'(x)=k^2+O(k)\) on \([k,k+1]\). Meanwhile the degree-deficit identity gives \(R=k+1-O(k^{-2})\): only \(O(k)\) edges have unequal endpoint degrees, and those degrees differ by at most two. The family approaches equality from the conjectured side without crossing it.
