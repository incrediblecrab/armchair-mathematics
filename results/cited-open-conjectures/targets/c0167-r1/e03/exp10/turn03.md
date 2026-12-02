REPORT:

**No counterexample exists in this family.** Over all \(a,b\ge2\), \(\ell\ge1\), and hub flips, the sharp infimum is
\[
\inf\bigl(R-\lambda_2-1\bigr)=\frac85+\frac8{\sqrt{30}}>3.
\]
It is approached by the unmixed graphs with \(a=b=2\) and \(\ell\to\infty\), but never attained. All 12,167 sampled tuples had certified positive gaps; the following certificate also excludes the untested parameters. It does not settle the conjecture for other graphs.

**Edge-count certificate.** Write \(G=R-\lambda_2-1\), \(K=k-1\), and \(e=\binom a2+ab\). Let \(J\) be the contribution to \(R\) from pairs of incident edges both internal to a decoration, counting both copies and using their final line-graph degrees. Those degrees are \(u=2h-2\) for clique edges and \(v=h+a-1\) for clique–independent edges. Thus
\[
J=2a\left[\frac{\binom{a-1}{2}}u+
\frac{(a-1)b}{\sqrt{uv}}+\frac{\binom b2}v\right]
+2b\frac{\binom a2}v.
\]

At either hub the incident edges have line degrees \(K+t_i\), with \(\sum_i t_i=1+2e\). Each pair contributes at least \(1/K-(t_i+t_j)/(2K^2)\), by AM–GM and the tangent bound for the reciprocal. The shared neighbor contributes \(1/k\). The remaining \(4e\) pairs each join a hub edge of line degree at most \(k+h-2\) to an internal edge of line degree at most \(u\). Consequently
\[
R\ge k+J-\frac{2e}{K}-\frac1{kK}
       +\frac{4e}{\sqrt{(k+h-2)u}}.
\]
The radical denominator is at most \(2(k-2)\), giving \(R>k+J\). When \(k\ge4h\), it is at most \(K\), giving the stronger \(R>k+J+(h-1)/k\).

**Spectral comparison.** Flips preserve the incident degree multisets. They only change signs in the odd block, whose largest eigenvalue is therefore at most the unmixed \(\rho(Q)\). The even block is unchanged, and deleting the shared-neighbor coordinate from it gives the unmixed odd block, so interlacing bounds its second eigenvalue by the same number. Hence \(\lambda_2+1\le\rho(Q)-1\), with equality when unmixed.

- For \(k\ge4h\), the positive vector \((1,1/k,2/k,2/k)\) gives \(\rho(Q)\le k+1+(h-1)/k\) by componentwise comparison. Thus \(G>J\).
- For \(h\ge10\), the vector \((1,1/k,1,(a+1)/k)\) gives \(\rho(Q)\le k+2a+1\). Since \(u\) is the largest internal line degree, counting internal pairs gives \(J\ge a(h-2)/2+ba(a-1)/(2(h-1))\). Thus \(G>J-2a\ge a(h-6)/2\ge4\).
- The remaining region is covered by the exact rational computation on all **1,980** tuples with \(4\le h<15\) and \(k<4h\). Put \(B=\sum_{ij\in E}2/(d_i+d_j)\le R\) on the line graph and \(x=B-5/2\). With \(L=x-1,\ U=x-(h+a-1),\ V=x-(a+1),\ D=UV-ab\), every tuple satisfied
  \[
  L>0,\quad U>0,\quad D>0,\quad
  ((x-k)L-\ell)D>L(aV+bU+2ab).
  \]
  These are the positive-definiteness conditions for the symmetrized \(xI-Q\). Thus \(x>\rho(Q)\) and \(G>7/2\) throughout this region.

Finally, the internal-pair bound gives \(J\ge7/2\) for \(h\ge5\); at \(h=4\), the only choice is \(a=b=2\), giving \(J=8/5+8/\sqrt{30}\) exactly. For fixed \(a,b\), the two hub cliques contribute \(k+O(k^{-1})\), the mixed pairs contribute \(O(k^{-1/2})\), and the hub–leaf principal block together with the large-\(k\) spectral bound gives \(\rho(Q)=k+1+O(k^{-1})\). Hence the unmixed gap tends to \(J\), establishing sharpness.
