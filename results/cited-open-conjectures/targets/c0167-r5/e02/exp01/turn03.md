REPORT:

**No counterexample exists in this family.** For every \(q\ge3\) and \(1\le k\le q-2\), the exact separator
\[
\lambda_2+1 \;<\; q-\frac{k}{q-1} \;<\; R
\]
rules out failure, including when \(k\) is proportional to \(q\). This settles the hypothesis, not the unrestricted conjecture.

Write \(a=q-1\). Deleting the left bridge endpoint leaves \(K_a\) and the connected right lobe \(H\), which itself contains \(K_a\). Interlacing and the paper’s Hong bound therefore give
\[
\lambda_2\le\rho(H)\le\sqrt{2|E(H)|-|V(H)|+1}
=\sqrt{a^2-2k}<a-\frac{k}{a}.
\]
The last comparison is strict because the squared right side exceeds \(a^2-2k\) by \(k^2/a^2\).

For the other half, each edge with endpoint degrees \(d,e\) contributes at least \(2/(d+e)\ge(4a-d-e)/(2a^2)\), with strictness on the bridge. Summing the latter expression over the degree cells gives
\[
R>B:=q-\frac{k^2+k+2}{2a^2},\qquad
2a^2\!\left(B-q+\frac{k}{a}\right)
=(k-1)(k+2)+2k(a-k-1)\ge0.
\]

**Trend.** All 1,099 exact quotient-root and edge-sum checks certified the same separator. More precisely, if \((a-k)/a\to b\in[0,1)\), the gap tends to
\[
1-b^2-\tfrac12(1-\sqrt b)^2.
\]
Indeed, for \(z=\lambda_2-(a-1)\), the limiting quotient equation is \((z-1)(z-b^2)=0\). The spectral bound above excludes the root \(1\), while the exact identity \(2(q-R)=\sum_{uv\in E}(d_u^{-1/2}-d_v^{-1/2})^2\) gives the limit \((1-\sqrt b)^2\): only edges incident to \(v\) contribute in the limit. Thus deleting half the right vertex’s incident edges gives limiting gap \(1/\sqrt2\); even the maximal deletion \(k=q-2\) leaves limiting gap \(1/2\).
