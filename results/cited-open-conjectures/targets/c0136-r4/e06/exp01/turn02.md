REPORT:

No counterexample. The proposed one-tail integral attains denominator valuation \(q=\lfloor 2g/(p-1)\rfloor\) in all **169 exact tests**. The critical-flow argument also gives the congruence in every genus. This rules out a deficit in Conjecture 1.2(iii); it does not rule out an excess from a different tuple.

**Exact computation.** I used the connected Liu–Xu recursion independently of the critical-flow argument. For \(p=(5,7,11,13,17,19)\), I tested \(0\le q\le(26,8,4,3,2,2)\), respectively, with every \(0\le r<s=(p-1)/2\) for which \(g=sq+r\ge2\). Every scaled integral had residue \((24^r r!)^{-1}\bmod p\), including
\[
15^{25}\langle\tau_2^{25}\tau_{126}\rangle_{51}\equiv4\pmod5.
\]
One reduced-fraction certificate is
\[
\langle\tau_3^7\tau_{53}\rangle_{23}
=\frac{6250823780728702945280770531}
{6291922318149906226012685580988046313793781760000000}.
\]
Its degree is \(74=3\cdot23-3+8\), and multiplying by \(105^7\) gives residue \(2\bmod7\). Thus its denominator valuation is exactly \(7\).

**Why the residue persists.** Write \(P=\epsilon D\), \(D=\partial_{t_0}\), \(L=P^2+2U\), and \(u_i=D^iU\). In the Witten–Kontsevich normalization,
\[
(2d+1)!!\,\partial_{t_d}L=\epsilon^{-1}[(L^{d+1/2})_+,L].
\]
The square-root recursion divides only by \(2\), and the commutator is divisible by \(\epsilon\). In characteristic \(p\), put \(B=(L^{p/2})_+\). Both \([B,L]\) and \([P^p,L]\) have order at most zero: the first because the omitted negative part has order at most \(-1\), the second by the binomial theorem. If \(B-P^p\) had leading coefficient \(f\) at order \(j\), its commutator at order \(j+1\) would give \(Df=0\). But \(f\) has weight \(p-j\in[1,p]\), with \(u_i\) of weight \(i+2\). Its degree in each jet is therefore less than \(p\); differentiating its highest occurring jet shows \(Df\ne0\). Hence \(B=P^p\bmod p\).

Consequently, for \(A=p!!\), the scaled critical flow on the jet ring is
\[
A\partial_{t_s}=\epsilon^{2s}E+pR,\qquad E(u_i)=u_{i+p},
\]
where \(E\) is extended as a derivation and \(R\) has \(p\)-integral coefficients with no negative dispersion powers. For \(d<s\), the entire flow \(A\partial_{t_d}\) is likewise \(p\)-divisible, since \((2d+1)!!\) is a \(p\)-unit.

Insert two \(\tau_0\)'s and raise the tail to \(b+2=pq+3r\). At zero times the background jets are integral (\(U(x)=x\)). By string and equation (16), the genus-\(j\) response of \(u_i\) to a tail \(\tau_B\) vanishes unless \(B=i+3j\), when it is \(1/(24^j j!)\); for \(j=0\) it is \(1\). The all-\(E\) term gives \(i=pq,\ j=r\). A term using \(\ell\ge1\) remainders carries \(p^\ell\), and the other \(q-\ell\) flows already consume genus \(s(q-\ell)\). Its response therefore has \(j\le s\ell+r<(p-1)\ell\), so \(\nu_p(j!)<\ell\). That term vanishes modulo \(p\).

Finally, double string acts as \((1+S)^2\), where \(S\) lowers one small exponent and raises the tail by one, summed over labeled small marks. Its inverse is finite because \(S\) is nilpotent. Every positive power of \(S\) introduces a flow with \(d<s\), so the same remainder estimate kills it. Thus the original eligible integral satisfies
\[
A^q\langle\tau_s^q\tau_b\rangle_g\equiv(24^r r!)^{-1}\not\equiv0\pmod p.
\]
Since \(\nu_p(A)=1\), this proves \(\nu_p(D_g)\ge q\). Holmes’s upper bound is \(q+\nu_p(q!)\), so equality follows whenever \(q<p\); for \(q\ge p\), this witness supplies only the lower bound.
