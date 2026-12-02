REPORT:

**No counterexample.** The balanced-tableau test rules out two families as locations of a first negative iterate: \(k=8\) for every \(n\ge8\), and the first index missed by the balanced bound in every row \(n=m^6\), \(m\ge8\). The evidence favors Conjecture 1.2, but these are local exclusions, not whole-row certificates.

**Fixed \(k=8\).** Write \(q_{n,k}=P_{n,k-1}P_{n,k+1}/P_{n,k}^2\). Its exact maximum at \(k=8\) occurs at \(n=16\):
\[
q_{16,8}=\frac{277583030534365034803}{459017238597014462403}.
\]
The initial ratio exceeds \(3/8\) **exactly for \(10\le n\le38\)**. In those rows, exact inward \(L\)-iteration first brings it to at most \(3/8\) at depth one, except for \(14\le n\le18\), which take depth two. This rules out a first failure at the site: once \(q\le3/8\), the next central entry is positive, and while the row remains nonnegative the next ratio is at most \((q/(1-q))^2\le9/25<3/8\).

Exact Gessel cumulative differences covered all 29,175 rows \(1281\le n\le30455\). The maximum there was at \(1281\), with
\[
\left\lfloor10^{60}q_{1281,8}\right\rfloor
=323358824160859396154658692913556438642673.
\]
For residues \(n\bmod8=0,\ldots,7\), respectively, the balanced-bound anchors were
\[
30456,\ 30153,\ 29970,\ 29867,\ 29836,\ 29869,\ 29974,\ 30159.
\]
At each anchor \(8B\le3\), and all forward differences of orders \(0\) through \(16\) of the stated degree-16 polynomial were positive. Its Newton expansion therefore certifies \(B(h+1)\le B(h)\) thereafter in that residue.

**Moving \(k\), \(n=m^6\).** At the first \(k>m\) with \(8B_k>3\), direct integer enclosures from Gessel’s determinant gave these exact floors. The actual ratios move *away* from the threshold even as the balanced bound stops certifying them.

| \(m\) | First missed \(k\) | \(e\) | \(\lfloor10^{18}2^e q_{n,k}\rfloor\) |
|---:|---:|---:|---:|
| 8 | 14 | 3879 | 1714884978294265844 |
| 9 | 16 | 6012 | 1427188731153250604 |
| 10 | 19 | 8015 | 1823221533145035427 |
| 11 | 21 | 11616 | 1998873091740038564 |

A sharper certificate covers **every** \(m\ge8\). Let \(f_s\) be the balanced tableau count, \(d_s=\binom{s}{n\bmod s}\), and \(F_s=\log(s^n d_s/f_s)\). In word RSK, \(\sum_\lambda f^\lambda d_\lambda=s^n\), where \(d_\lambda\) counts semistandard tableaux on \([s]\). The hook and Weyl formulas show that \(f^\lambda/d_\lambda\) is maximized at the balanced shape. Hence \(P_{n,s}\le s^{2n}e^{-F_s}\), and
\[
q_{n,k}\le C_k:=B_k e^{-F_{k-1}-F_{k+1}}.
\]
For all 120 first-missed sites with \(8\le m\le127\), rational interval comparisons certified \(C_k\le2^{-1483}\); the weakest bound was at \((m,k)=(8,14)\).

For \(m\ge128\), put \(J_s=\binom{s}{2}\) and \(H_s=\log(n/s^2)\). The balanced hook factors give
\[
J_sH_s\le F_s\le J_sH_s+J_s\log(1+s^2/n)+s^2+(s-1)\log(n+1).
\]
These bounds give \(B_m<3/8<B_{m^2}\), so a first miss \(k\) exists. Using \(B_{k-1}\le3/8\) and transferring the decay term \(D_s=-2n\log(1-s^{-2})\) via \(D_k/D_{k-1}\ge1-2/k\) gives \(\log C_k\le-(96/215)J_kH_k\). Thus \(q_{n,k}\le2^{-51609}\) throughout this remaining family. The first index missed by \(B\) is not a promising counterexample site; indices farther into the row remain unresolved.
