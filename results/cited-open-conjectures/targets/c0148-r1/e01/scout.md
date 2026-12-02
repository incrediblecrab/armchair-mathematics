**The triple-resonance family cannot give a counterexample:** for \(\mu=(2m+2,m+1)\), the proposed \(F\) is Schur positive for every \(m\ge1\), in any number of variables. For the other two hypotheses, there are exact tests using older constructions, but I have no counterexample certificate and no conclusion about Wilson’s conjecture in general.

**1. Triple resonance: use the Jing–Józefiak two-row formula (1992).** Put \(h=m+1\), \(Y=(1,q,\ldots,q^{m-1})\), and write \([a]=(1-q^a)/(1-q)\). Specializing their expansion of \(Q_{(2h,h)}\) in products of one-row functions gives
\[
F=C\sum_{i=0}^{h}
 q^{m(h-i)}{m+i-1\brack i}_q
 \frac{[h+2i]}{[h+i]}
 \prod_{j=1}^{i}\frac{[h+j]}{[j+1]}\;
 e_{2h+i}[XY]\,e_{h-i}[XY],
\qquad
C=([h]!)^2\prod_{j=1}^{h}[j+1].
\]
Here \(XY\) consists of the letters \(x_aq^b\) for \(0\le b<m\). Two normalization details matter: \(C\) is Macdonald’s factor \(c'_\mu/(1-q)^{3h}\), since \(J_\mu=c'_\mu Q_\mu\); and the one-row generating function gives \(Q_{(a)}(X;q,q^{-m})=(-1)^a q^{-ma}e_a[XY]\).

The sign check is termwise. For \(i>0\), the numerator at \(j=i\) cancels \([h+i]\); every denominator \([j+1]\) cancels a factor of \(C\). For \(i=0\) the ratio is already one. Each remaining scalar is in \(\mathbb Z_{\ge0}[q]\). Dual Cauchy gives \(e_a[XY]=\sum_{\eta\vdash a}s_\eta[X]s_{\eta'}[Y]\), and the Littlewood–Richardson rule preserves positivity in the product. Thus even the coefficients *below* \(\nu\) are covered, without specializing a potentially singular \(P_\mu\).

**2. Large \(\lvert k\rvert\): use Frobenius characters and direct binomial extraction.** For the two degree-eight shapes, the Haglund–Haiman–Loehr formula for \(\widetilde H_\mu\), followed by the Frobenius character formula and Murnaghan–Nakayama, gives a finite route to the integers \(c_{ab}=[q^at^b s_\lambda]J_\mu\). Once those are known, interpolation is unnecessary: the boundary coefficient is exactly
\[
(-1)^n\sum_{a,b}c_{ab}
 \binom{(h-B+b)m+s-a+n-1}{n-1},
\]
where a summand is omitted if \((h-B+b)m+s-a<0\). For the stated shapes and \(s=0,1,2\), the retained set is fixed for \(m>D\). This gives the polynomial for root isolation directly, with no risk of mistaking a negative numerator coefficient for a certificate.

**3. The \(q=1\) test: use the Knop–Sahi integral Jack tableau formula (1997).** With the standard integral Jack normalization \(J_\mu^{(\alpha)}\), the exact quantity to test is
\[
L(m)=m^n[s_\lambda]J_\mu^{(-1/m)}.
\]
To check the sign and parameter, first take \(m=-j\), \(j>0\). The monic limit has Jack parameter \(1/j\), and each integral-form factor divided by \(q-1\) tends to \(-\bigl(\operatorname{arm}+j(\operatorname{leg}+1)\bigr)\). This gives the displayed identity at the regular samples and hence by polynomial continuation. Knop–Sahi computes the **integral** Jack polynomial directly, so negative rational parameters need no singular monic orthogonalization. Converting its monomial coefficients to Schur coefficients by inverse Kostka gives \(L(m)\) for the entire proposed family. A negative value settles the test immediately; a zero still requires the separate nonzero specialization certificate.
