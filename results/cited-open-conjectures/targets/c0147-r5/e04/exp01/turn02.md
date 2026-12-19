REPORT:

**No counterexample occurs in the six requested cases.** For \(\mu=(4,3^r,2,1)\), every \(\lambda\le\mu\) was included. Across 404 Schur coefficients and 99,202 scalar coefficients \([q^d s_\lambda]\), **93,783 were positive, 5,419 were zero, and none was negative**.

| \(r\) | \(k\) | Nominal degree \(D\) | Shapes \(\lambda\) | Positive entries | Zero entries |
|---:|---:|---:|---:|---:|---:|
| 3 | 3 | 141 | 48 | 6,242 | 574 |
| 3 | 4 | 188 | 48 | 8,608 | 464 |
| 4 | 3 | 195 | 66 | 12,002 | 934 |
| 4 | 4 | 260 | 66 | 16,450 | 776 |
| 5 | 3 | 258 | 88 | 21,349 | 1,443 |
| 5 | 4 | 344 | 88 | 29,132 | 1,228 |

The computation used four-variable Macdonald branching and Schur alternant extraction to form \(T_{\alpha\beta}=[s_\beta]P_\alpha(x;q^k,q)\) on \(\alpha,\beta\ge\mu'\). Solving \(Tv=e_{\mu'}\) and multiplying \(v_{\lambda'}\) by the normalized cell product from (1.1) gave each Schur coefficient exactly through degree \(\lfloor D/2\rfloor\); reciprocity supplied the remaining degrees. For example, at \(\mu=(4,3^5,2,1)\) and \(\lambda=(4,3^4,2^2,1^2)\),
\[
[q^{172}s_\lambda]\frac{J_\mu(x;q,q^4)}{(1-q)^{22}}
=147285246444044108706856.
\]

The only identically zero Schur coefficients were \(\lambda=(1^{|\mu|})\) at \(k=3\), one for each \(r\). Each of the other 401 was strictly positive from its first occupied degree to its last, with no gaps. This rules out the proposed six cases as counterexamples, but does not settle Haglund’s conjecture.
