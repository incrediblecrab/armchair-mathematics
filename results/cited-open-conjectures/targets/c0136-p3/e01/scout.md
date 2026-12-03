**No counterexample from the equal-exponent family or either proposed deficit.** The residue \(p^{p+1}S(g,p)\bmod p\) is zero for all four primes. At \((g,p)=(12,7)\) and \((15,11)\), explicit descendants attain the conjectured exponent, so neither pair has a deficit. The two-distinguished-mark family is only partly resolved.

The useful older construction is **Kontsevich’s trivalent ribbon-graph formula**. The deductions below are from that formula and elementary cyclic-cover counting; I am not attributing the congruences themselves to a paper.

Write \(q=2g-2+n\). Kontsevich’s formula, with **labelled faces**, is
\[
 K_{g,n}(x)=
 \sum_d\langle\textstyle\prod_i\tau_{d_i}\rangle_g
       \prod_i\frac{(2d_i-1)!!}{x_i^{2d_i+1}}
 =2^q\sum_\Gamma\frac1{|\operatorname{Aut}\Gamma|}
       \prod_{e}\frac1{x_{l(e)}+x_{r(e)}}.
\]
The important distinction for this problem is **\((2d_i-1)!!\), not \((2d_i+1)!!\)**. The price for removing those factors is that graph automorphisms must be counted.

For \(p\ge5\), a graph with \(p\mid|\operatorname{Aut}\Gamma|\) has a unique subgroup of order \(p\): automorphisms act faithfully by rotations on the boundary of any one labelled face, since fixing a dart fixes the connected ribbon graph. The subgroup acts freely on vertices and edges. Its quotient has the same \(n\) faces and genus \(h\) given by \(q=p(2h-2+n)\). Over a fixed quotient graph \(\bar\Gamma\), the total automorphism weight of the covers is
\[
 \frac{p^{2h}b_n}{p\,|\operatorname{Aut}\bar\Gamma|},
 \qquad b_n=\frac{(p-1)^{n-1}+(-1)^n}{p}.
\]
Indeed, \(b_n\) counts nonzero boundary monodromies summing to zero in \(\mathbb F_p\), modulo simultaneous scaling. The handles give \(p^{2h}\) choices; the denominator accounts for deck transformations and quotient automorphisms. Every edge factor of \(\bar\Gamma\) occurs \(p\) times upstairs.

**Equal exponents.** Here \(q=p^2,\ n=p,\ h=1\). The quotient has \(6p\) darts, so its automorphism order divides \(6p\). Thus the \(p^2\) handle choices cancel *both* possible denominator powers of \(p\) in the cover weight. Graphs without \(p\)-symmetry already have \(p\)-integral weight. Consequently every Laurent coefficient of \(K_{g,p}\) is \(p\)-integral: the edge denominators are nonzero polynomials modulo \(p\). For the constant tuple, \((2d-1)!!=(3p-2)!!\) contains exactly one factor of \(p\). Hence \(\nu_p(\langle\tau_d^p\rangle_g)\ge-p\). By the orbit argument and bound in the question, **\(r=0\) for \(p=5,7,11,13\)**.

**Explicit attainment certificates.** When the quotient has genus zero, \(q=p(n-2)\). A genus-zero graph with \(n\ge3\) labelled faces cannot itself have \(p\)-symmetry: a further quotient would require \(2h'-2+n=(n-2)/p<n-2\). Multiply Kontsevich’s formula by \(p\) and reduce modulo \(p\). Only the covers survive, and Frobenius on the edge factors gives
\[
 pK_{g,n}(x)\equiv b_n K_{0,n}(x_1^p,\ldots,x_n^p)\pmod p.
\]
Thus for \(d_i=pe_i+(p-1)/2\), \(\sum e_i=n-3\), the coefficient certificate is
\[
 p\,\langle\textstyle\prod_i\tau_{d_i}\rangle_g\prod_i(2d_i-1)!!
 \equiv b_n\,\frac{(n-3)!}{\prod_i e_i!}\prod_i(2e_i-1)!!\pmod p.
\]
Using \(m=\lfloor2g/(p-1)\rfloor\), this gives the following nonzero units after removing the double factorials:

| \((g,p)\) | Descendant \(I\) | \(m\) | \(p^m I\bmod p\) |
|---|---|---:|---:|
| \((10,5)\) | \(\langle\tau_{12}^2\tau_2^5\rangle_{10}\) | 5 | 2 |
| \((21,7)\) | \(\langle\tau_{24}^2\tau_3^7\rangle_{21}\) | 7 | 1 |
| \((12,7)\) | \(\langle\tau_{10}^3\tau_3^3\rangle_{12}\) | 4 | 5 |
| \((15,11)\) | \(\langle\tau_{16}^2\tau_5^3\rangle_{15}\) | 3 | 8 |

For example, the \((12,7)\) row has \(e=(1,1,1,0,0,0)\), so the right side is \(5\cdot3!\equiv2\bmod7\). The product of double factorials divided by \(7^3\) is \(-1\bmod7\), giving \(7^4I\equiv5\). The last two rows, together with the stated upper bound, prove equality for \(D_g\) at both proposed deficit pairs without partition enumeration.

**Remaining two-mark search.** The specific \(\langle\tau_{24}^2\tau_2^{14}\rangle_{21}\) is not a witness: \(q=56,\ n=16\), and a 7-fold quotient would require \(2h-2+16=8\), which is impossible. Its graph coefficient is therefore 7-integral, and \((47!!)^2(3!!)^{14}\) has valuation 6, giving \(\nu_7(I)\ge-6\).

For the other completions, **DVV in double-factorial normalization** is a useful exact sieve. Set \(Q=\prod_i(2d_i+1)!!\) and \(N=QI\). In DVV the merge multiplier becomes \(2d_j+1\), and the splitting terms have multiplier \(1/2\); the stable seeds are \(1\) and \(1/8\) in this normalization. Thus \(N\) can be computed modulo powers of \(p\) without dividing by \(p\). At the proposed parameters, if \(s=\nu_p(Q)>p\), an excess occurs **exactly when** \(N\not\equiv0\bmod p^{s-p}\). I have not evaluated all those partitions, so the two-mark family as a whole is not excluded.
