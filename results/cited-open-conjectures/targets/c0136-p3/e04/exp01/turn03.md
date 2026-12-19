REPORT:

**No counterexample among the four parents.** The proposed genus-21 integral has \(\nu_5(I)=-8\), not \(-11\). Its identified split does have valuation \(-11\), but the other DVV terms cancel it. The variant that raises a \(\tau_2\) in both children attains the conjectured denominator exponent \(10\), ruling out a deficit at \((21,5)\).

For the proposed parent, exact labelled DVV with the closed two- and three-point base cases gives
\[
I=\langle\tau_2^{11}\tau_{24}\tau_{27}\rangle_{21}
=\frac{8144744739823852376012451554657339978233}
       {322004714288878410807543131956838400000000}.
\]
With the \(\tau_2\) pivot fixed, the identified split contributes
\[
S=\frac{\binom{10}{5}}{15}
  \langle\tau_0\tau_2^5\tau_{24}\rangle_{10}
  \langle\tau_0\tau_2^5\tau_{27}\rangle_{11}
 =\frac{4240115239022041445837}{2035119288406805609816103321600000000000}.
\]
The two split orders account for the DVV factor \(1/2\). The cancellation certificate is \(5^{12}S\equiv20\) and \(5^{12}(I-S)\equiv5\pmod{25}\).

| Parent exponents (powers denote multiplicities) | Split multiplicity | \(\nu_5(I)\) | \(\nu_5(S)\) | \(\nu_5(I-S)\) | \(5^{12}(I,S,I-S)\bmod 25\) |
|---|---:|---:|---:|---:|---|
| \(2^{11},24,27\) | 252 | \(-8\) | \(-11\) | \(-11\) | \((0,20,5)\) |
| \(2^{10},3,23,27\) | 126 | \(-8\) | \(-11\) | \(-11\) | \((0,20,5)\) |
| \(2^{10},3,24,26\) | 126 | \(-9\) | \(-8\) | \(-9\) | \((0,0,0)\) |
| \(2^9,3^2,23,26\) | 140 | \(-10\) | \(-7\) | \(-10\) | \((0,0,0)\) |

The last row gives the explicit lower-bound witness
\[
\langle\tau_2^9\tau_3^2\tau_{23}\tau_{26}\rangle_{21}
=\frac{240668304987288186488534304523165930114728977}
       {172965726737810729694190703172648960000000000}
\]
in lowest terms. Thus \(10\le\nu_5(D_{21})\le12\), with the upper bound from Holmes. These four tuples are consistent with equality at \(10\); they do not exclude an excess from another tuple.
