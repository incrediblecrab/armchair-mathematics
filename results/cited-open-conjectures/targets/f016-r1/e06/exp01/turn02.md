REPORT: No counterexample. Every coefficient of \(h_N^*(P,\rho;t)\) was effective in all **1,425 faithful constructions** tested. This exhausts every proper subgroup \(K\) of the two proposed groups and every \(K\)-set \(Y\) of size \(2\le r\le12\), up to \(K\)-set isomorphism for each \(K\).

| \((G,N)\) | Faithful cases | Cases with \(r\nmid N\) | Irrep–degree multiplicities checked | Negative |
|---|---:|---:|---:|---:|
| \((Q_8,4)\) | 152 | 144 | 65,305 | 0 |
| \((\mathrm{UT}_3(\mathbb F_3),3)\) | 1,273 | 1,235 | 1,619,365 | 0 |

With \(q=t^{1/N}\), I computed each class trace by exact polynomial division:
\[
H_g(q)=
\frac{(1-q^N)D_X(g,q^N)D_B(g,q^r)}
     {(1-q^r)D_B(g,q^N)D_X(g,q)}.
\]
Every division had zero remainder. I checked every irreducible character inner product from degree \(0\) through \(D=N(|X|-|B|+1)-r\). In all **1,379 cases with \(r\nmid N\)**, every multiplicity in the interior range \(N<k<D-N\) was strictly positive. For each tested \(r\nmid N\), the minimum in that range was already attained at \(k=N+1\).

The two smallest interior multiplicities can be rebuilt as follows. In both cases \(r=N+1\), so the coefficient trace is \(T_g(r)=F_g(r)-\operatorname{tr}(g\mid\widetilde M_{\mathbb C})F_g(1)\). At height \(r\), the residual count is particularly simple: start with the \(g\)-fixed degree-\(r\) monomials on \(X\), subtract one full-block monomial for each fixed block, and add back the single common token.

- **\(Q_8\): minimum \(242\).** Take \(K=\langle i\rangle\), \(Y=K/\{1\}\sqcup K/K\), so \(r=5\). On representatives \((1,-1,i,j,ij)\), the \(q^5\) traces are \((1911,39,7,1,1)\). The linear character \(i\mapsto-1,\ j\mapsto1\) has multiplicity \((1911+39-14+2-2)/8=242\).
- **\(\mathrm{UT}_3(\mathbb F_3)\): minimum \(35\).** Write \((a,b,c)\) for entries \((12,23,13)\). Take \(K=\{(a,0,c)\}\), \(L=\{(a,0,0)\}\), and \(Y=K/L\sqcup K/K\), so \(r=4\). Put \(A=(1,0,0)\), \(B'=(0,1,0)\), \(Z=(0,0,1)\). On rational class representatives \((1,Z,A,B',AB',A(B')^2)\), the \(q^4\) traces are \((1243,19,112,1,1,1)\). For \(\chi(a,b,c)=e^{2\pi i a/3}\), the multiplicity is \((1243+2\cdot19-3\cdot112+6-3-3)/27=35\).

The proposed family is ruled out **in the tested range**, including every case there where the common barycenter misses the scaled lattice. This supports effectiveness but does not settle larger \(r\) or the general implication in Question 3.10.
