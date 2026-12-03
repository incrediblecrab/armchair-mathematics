REPORT:

**The proposed 10-dimensional join is a counterexample to Stapledon’s Conjecture 12.2.** Every coefficient of its equivariant \(H^*\)-polynomial is effective. If its volume were the permutation character of a \(G\)-set \(X\), however, the sign representation of \(S_3\) would have multiplicity \(-10\) in \(\mathbb C[X^{C_5}]\).

**Construction.** Let \(G=S_3\times C_5\), with \(C_5=\langle z\rangle\), and put \(u=(1,1,1)\). Take
\[
S=\operatorname{conv}\{(0_3,1),\,(-e_i,-1),\,(u-e_i,-1):1\le i\le3\}\subset\mathbb R^4.
\]
In the lattice \(\Lambda=\mathbb Z^5/\mathbb Z(1,1,1,1,1)\), take \(B=\operatorname{conv}\{\bar e_1,\ldots,\bar e_5\}\), and put \(T=[-1,1]\times B\). The group \(S_3\) permutes the first three coordinates of \(S\) and acts by sign on the interval; \(z\) cycles the five coordinates of \(B\). All other actions are trivial. Homogenize \(S\) and \(T\) separately at height one, then take their convex hull in the direct sum of their homogenized lattices, with height the sum of the two heights. This gives \(J=S*T\) of dimension \(4+5+1=10\).

**Exact fixed-point computation.** To enumerate \((x,w)\in kS\), put \(a=(k-w)/2\) and \(b=(a+\sum_i x_i)/3\). The slice at \(w\) is \(a\operatorname{conv}\{-e_i\}+[0,a]u\), so membership is equivalent to
\[
-k\le w\le k,\qquad \max(0,x_1,x_2,x_3)\le b\le a.
\]
Enumerating integral \(x\in[-k,k]^3\) constant on the cycles of \(s\) gives the following counts and numerators. Coefficient vectors are in ascending degree.

| \(s\) | Fixed counts, starting at \(k=0\) | \(\varphi_S[t](s)\) |
|---|---|---|
| \(e\) | \(1,9,43,139,351\) | \((1,4,8,4,1)\) |
| \((12)\) | \(1,5,19,47,97,173,283,431\) | \((1,2,6,2,1)\) |
| \((123)\) | \(1,3,7,13,21,31,43,57,73\) | \((1,1,2,1,1)\) |

These counts determine the **full** series: for cycle lengths \(\ell_1,\ldots,\ell_m\), the fixed polytope has dimension \(m+1\) and denominator dividing \(\operatorname{ord}(s)\), by orbit-averaging its vertices. The table gives \(m+2\) counts per residue class, enough to determine each Ehrhart constituent. Multiplying the resulting series by \((1-t)^2\prod_i(1-t^{\ell_i})\) gives the displayed numerators.

For \(B\), each lattice class has a unique integral representative \(y\) with \(\min_i y_i=0\); it belongs to \(kB\) exactly when \(\sum_i y_i\le k\). Thus its fixed-count series at \(z^r\) is
\[
E_r=\frac{1-t^5}{(1-t)D_r},\qquad D_0=(1-t)^5,\quad D_{r\ne0}=1-t^5.
\]
The interval contributes \(2k+1\) fixed points for even \(s\), and one for odd \(s\). Hence the prism series is \(E_r+2tE_r'\) for even \(s\), and \(E_r\) otherwise. Multiplying by the prism determinant \((1-\operatorname{sgn}(s)t)D_r\), and writing \(F=t+t^2+t^3+t^4\), \(C=(1+t)(1+F)\), gives
\[
\varphi_T[t](s,z^r)=
\begin{cases}
C+10F,&s\text{ even and }r=0,\\
C,&\text{otherwise}.
\end{cases}
\]

**Effectiveness certificate.** The join cone is the product of the two cones, so both fixed-count series and determinants multiply. Taking character inner products of \(\varphi_J=\varphi_S\varphi_T\) gives the table below. Column \(i\) gives the multiplicity in **both** degrees \(i\) and \(9-i\); all degrees above nine vanish. Here \(\eta\) denotes any individual nontrivial character of \(C_5\).

| Irreducible of \(S_3\times C_5\) | 0 | 1 | 2 | 3 | 4 |
|---|---:|---:|---:|---:|---:|
| trivial \(\otimes 1\) | 1 | 5 | 14 | 25 | 30 |
| trivial \(\otimes\eta\) | 0 | 1 | 3 | 7 | 9 |
| sign \(\otimes 1\) | 0 | 1 | 2 | 5 | 7 |
| sign \(\otimes\eta\) | 0 | 1 | 3 | 7 | 9 |
| standard \(\otimes 1\) | 0 | 1 | 6 | 13 | 16 |
| standard \(\otimes\eta\) | 0 | 0 | 2 | 6 | 8 |

**Permutation obstruction.** At \((s,z)\), the prism contributes \(C(1)=10\), so the volume values for \(s=e,(12),(123)\) are respectively \(180,120,60\). Since \(\operatorname{ord}(s)\) is coprime to five, \((s,z)\) generates \(\langle s\rangle\times C_5\). Thus for a permutation character these three values would count the fixed points of \(s\) on the \(S_3\)-set \(X^{C_5}\). Its sign multiplicity would have to be
\[
\frac{180-3\cdot120+2\cdot60}{6}=-10.
\]
This rules out a permutation representation despite the coefficientwise effectiveness above.
