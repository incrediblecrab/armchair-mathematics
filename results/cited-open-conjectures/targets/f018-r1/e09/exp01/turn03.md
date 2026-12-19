REPORT:

Every \(03\)-row of \(15^A24^B25^C57^D17^E18^F\) in the \(A_6\) seed \(S=(03,36,06,02,35,68)\) is log-concave for arbitrary nonnegative powers. The offset \(K\) does not need to vanish. This rules out the tested family and direction as a source of counterexamples; it does not settle \(A_6\) globally.

**Exact computations.** For eight power vectors, the offset formula matched all **121,495** nonzero Laurent coefficients from independent Ptolemy expansions. All **71,034** consecutive triples with positive endpoints passed strictly, including checks for missing midpoints. The minimum \(M^2/(LR)\) was \(25/16\). Another 3,001 rows checked by the transfer formula gave **92,339** strict inequalities across all nine sign combinations of \(K\) and \(w-H\); the smallest ratio lay in \([1.046726,1.046727)\).

For a reproducible mixed case, take powers \((2,2,2,3,3,4)\) and loads \((j,k,\ell,\delta,h)=(1,2,6,3,9)\). Here \(K=-1\), \(w-H=1\), and three distinct \(g\)'s contribute. The full row at Laurent exponents \((q-10,1,-4,0,4,-3)\), for \(q=0,1,2,3\), is
\[
(220920,\ 460890,\ 304560,\ 62664).
\]
At \(q=1\), \(M^2-LR=145136196900>0\).

**Why the result extends to all powers.** In the supplied extraction, choosing \(m-d\) and \(d\) constant-in-\(t\) terms from the \(A,Q\) factors leaves
\[
[u^\ell](1+u)^{A+Q+g}\left(\frac{u}{1+u}\right)^{A+Q-m}
=\binom{m+g}{m-K}.
\]
Thus the offset changes exactly the claimed binomial. Put \(r=m-K,\ v=g+K\), and \(p_v=d_g(w+g)!/v!\) on feasible indices, zero elsewhere. For \(s=\delta-g\),
\[
v!p_v=G!\binom Dg\,\frac{b_s}{\binom Gs}\,\frac1{s!}.
\]
This is log-concave with interval support: \(b_s/\binom Gs\) is log-concave by ultra-log-concave convolution, since the two binomial-normalized input sequences are \(1\) and \(\binom{J+i}{k}\). The latter has interval support even when \(J<0\).

Cancelling factorials gives
\[
r!(H-m)!\,S_m=\sum_v p_v\frac{(r+v)!}{(r+v+w-H)!}.
\]
If \(H\ge w\), the factorial ratio is a falling factorial, log-concave in \(r+v\) with zeros below its support. Convolution with reflected \(p_v\), then multiplication by \(1/[r!(H-m)!]\), proves log-concavity of \(S_m\).

If \(b=w-H>0\), the right side is the \(r\)-th moment on \([0,1]\) of \(f(t)=(1-t)^{b-1}P(t)/(b-1)!\), where \(P(t)=\sum_v p_vt^v\). To see that \(f\) is log-concave, note that \(P^{(i)}(t)\) is the convolution of \(v!p_v\) with the reflected sequence \(t^j/j!\), evaluated at \(i\). Hence \(P'(t)^2\ge P(t)P''(t)\). The normalized-moment inequality for a log-concave density gives log-concavity of its moments divided by \(r!\); multiplying by \(1/(H-m)!\) again gives gapless log-concavity of \(S_m\).

Finally, \(\eta_d=\binom Qd\sum_m\binom A{m-d}S_m\) inherits gapless log-concavity by convolution and pointwise multiplication. The row polynomial is therefore a positive scalar times the translation \(z\mapsto1+z\) of \(\sum_d\eta_d z^{H-d}\). Translation preserves coefficient log-concavity: \(F\mapsto F+\epsilon F'\) preserves it by the adjacent coefficient inequalities, and \((1+\partial/N)^NF\to F(1+z)\). Thus \(a_q^2\ge a_{q-1}a_{q+1}\) for every row offset, not just those sampled.
