REPORT:

**Conjecture 1.1(2) is false for both properties.** In the type \(A_7\) decagon, take \(M=p_{18}^{19}p_{36}\). In the initial seed
\[
(a,b,c,z,d,e,f)=(p_{02},p_{24},p_{04},p_{05},p_{57},p_{79},p_{59}),
\]
the entire \(z\)-slice at fixed \((a,b,c,d,e,f)\)-exponents \((-11,8,-9,4,-19,3)\) is
\[
[a^{-11}b^8c^{-9}d^4e^{-19}f^3]M
=5{,}370{,}856{,}920\,z^{-9}(27+26z+27z^2).
\]
At \(q=-8\), log-concavity fails because \(26^2=676<729=27^2\). The same three consecutive coefficients form a strict valley, so unimodality fails as well.

**Exact coefficient certificate.** Clear the Ptolemy denominators by writing \(N_{18}=acefz\,p_{18}\) and \(N_{36}=bcdfz\,p_{36}\). The target exponent of \(e\) in \(N_{18}^{19}N_{36}\) is zero, so only the constant terms in \(e\) contribute. Ptolemy gives
\[
\begin{aligned}
N_{18}|_{e=0}&=(d+f)(acf+a+(b+c)z),\\
N_{36}|_{e=0}&=cdf(a+c)+(a+c+bz)(d+fz).
\end{aligned}
\]
Direct integer multiplication gives
\[
[a^8b^9c^{11}d^5f^{23}]\,(N_{18}^{19}N_{36})|_{e=0}
=145013136840z^{11}+139642279920z^{12}+145013136840z^{13}.
\]
The denominator contributes \(z^{-20}\), giving the slice above.

For the comparison seed, take the triangulation \(\{13,36,68,18,16,35,08\}\). It contains both \(18\) and \(36\), so the **same \(M\)** is a single monomial there. Every nonzero coordinate slice is a singleton, hence both log-concave and unimodal. This gives a negative answer to Question 8.2 without relying on the fan theorem.

All \(z\)-slices passed for the 2,079 monomials of total degree at most eight in the specified family. In the restricted \(p_{36}p_{18}^{m}\) slice search, \(m=19\) was the first tested power with a strict valley.
