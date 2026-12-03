REPORT:

**Neither line action gives a counterexample.** For every \(n\ge4\), the sharp minimum of \(\delta(\mathrm{PSU}_n(2))\) on nonsingular lines is \(67/160\); on isotropic lines it is \(19/45\). Both minima occur only at \(n=4\), and both exceed \(89/325\). This settles the tested hypothesis, not Question 2.24 in general.

| \(n\) | Nonsingular lines | Isotropic lines |
|---:|---:|---:|
| 4 | \(67/160\) | \(19/45\) |
| 5 | \(5593/12672\) | \(677/1485\) |
| 6 | \(1764737/3870720\) | \(4453/10395\) |
| 9 | \(6794450988656011/15388284309995520\) | \(8495190401/19490780925\) |

**Exact computation.** Put \(P_s=\prod_{j=1}^s(1-(-1/2)^j)\). For a scalar Jordan partition \(\lambda\) with column lengths \(\lambda'_i\) and part multiplicities \(m_i\), I used the reciprocal centralizer weight
\[
w(\lambda)=2^{-\sum_i(\lambda'_i)^2}\prod_i P_{m_i}^{-1}.
\]
A fixed line is an eigenline. To exclude nonsingular eigenlines, I retained partitions with \(m_1=0\); to exclude isotropic eigenlines, I retained only \(\varnothing\) and \((1)\). Writing \(B\) for the corresponding restricted series, \(A(t)=\sum_{s\ge0}2^{-s}t^s/P_s\), and \(R=B/A\), I computed the determinant-one coefficient
\[
\delta_n=[t^n]\left(\frac{R(t)^3}{1-t}+2R(t)R(\omega t)R(\omega^2t)\right)
\]
through \(n=48\) in exact rational arithmetic. Central scalars fix every line, so passing from \(\mathrm{SU}\) to \(\mathrm{PSU}\) preserves the proportion. The finite minima were unique, and the \(n=5\) nonsingular value matches the supplied cross-check.

**Certificate for all larger ranks.** The proportions converge nonmonotonically to \(L=R(1)^3\). Truncation at degree 48 gives
\[
441454803<10^9L_{\rm non}<441454804,\qquad
435976901<10^9L_{\rm iso}<435976902.
\]
Indeed, \(P_s\ge1\) by pairing adjacent factors, so the omitted tail of \(B(1)\) is at most \(2^{-48}\). For \(1/A(1)=\prod_{i\ge1}(1+(-1/2)^i)\), the omitted product lies between \(1-2^{-48}\) and its reciprocal.

At \(\rho=3/2\), the weighted absolute coefficient sum of either \(R\) is at most
\[
B(\rho)\prod_{i\ge1}(1+\rho/2^i)
\le 4\,\frac{(1+\rho/2)(1+\rho/4)}{1-\rho/4}=\frac{77}{5}.
\]
Thus the omitted tail of \(R^3\) and the determinant correction together give
\[
|\delta_n-L|\le (77/5)^3(2+\rho^{-1})\rho^{-n}.
\]
For every \(n\ge49\), this certifies \(\delta_n>441431891/10^9\) on nonsingular lines and \(\delta_n>435953989/10^9\) on isotropic lines, both strictly above their respective rank-four minima.
