REPORT:

**No counterexample occurs in this rank-five family.** Direct LR tableau enumeration agreed with the proposed coefficient formula in all 162 tests: every \(0\le s\le kt\) for \(k=2,3,4\), \(t=2,3\), and \(M=1,2,3\), plus \(M=4,5,6\) for the three controls at \(t=2\).

| \((k,s)\) | \((\lambda,\mu,\nu)\) at \(t=2\), trailing zeros omitted | Direct counts \(C(1),\ldots,C(6)\) | Exact \(C(M)\) |
|---|---|---|---|
| \((2,2)\) | \(((4,2),(4,4,4,2),(6,4,4,4,2))\) | \(3,5,7,9,11,13\) | \(2M+1\) |
| \((3,1)\) | \(((6,4,2),(6,6,4,2),(7,6,6,6,5))\) | \(3,6,10,15,21,28\) | \(\binom{M+2}{2}\) |
| \((4,1)\) | \(((8,6,4,2),(8,6,4,2),(9,8,8,8,7))\) | \(4,10,20,35,56,84\) | \(\binom{M+3}{3}\) |

**All-stretch certificate.** Put \(V=V_{M\lambda}\), \(S_j=\mathrm{Sym}^j(\mathbb C^5)\), and \(m=sM\). Removing the common determinant twist identifies \(C(M)\) with the multiplicity of weight-\((m,0,0,0,-m)\) irreducible in \(\mathrm{End}(V)\). By Pieri, \(\mathrm{End}(S_j)\) contains exactly one copy of each such irreducible indexed by \(0\le m\le j\), and no others. Thus \(C(M)=H_m-H_{m-1}\), where
\[
H_j=\dim\mathrm{Hom}_{GL_5}(\mathrm{End}(S_j),\mathrm{End}(V))
=\dim\mathrm{End}_{GL_5}(V\otimes S_j),\qquad H_{-1}=0.
\]
Pieri makes \(H_j\) the number of horizontal \(j\)-strips addable to \(M\lambda\) within five rows. By the paper’s interlacing criterion (Lemma 4.5), the top-row increment is unrestricted, and the \(k\) available lower-row increments are independently capped at \(tM\). Strips with a positive top-row increment are in bijection with strips of size \(j-1\) by deleting one top-row cell. The difference therefore counts exactly
\[
C(M)=\#\{x\in\{0,\ldots,tM\}^k:\ \textstyle\sum_i x_i=sM\}.
\]

This also classifies **every** base-three case here, not just the samples. The coefficients of \((1+\cdots+z^t)^k\) are symmetric and unimodal by convolution. For \(k=2\) the base count is \(1+\min(s,2t-s)\). For \(k=3\) the coefficients start \(1,3,6\), and for \(k=4\) they start \(1,4\). Hence, up to \(s\leftrightarrow kt-s\), only \((2,2)\) and \((3,1)\) have base count three for any \(t\ge2\). In both, \(sM\le tM\), so the caps do not remove any weak compositions, giving the two conjectured branches for every stretch. The cubic control misses the premise by exactly one tableau; it does not challenge the general conjecture.
