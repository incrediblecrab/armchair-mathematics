REPORT:

**No member of the proposed family is a counterexample.** For every \(m\ge2\), \(q_w(x)=0\), but the cover
\[
y=(6m-3,\;4-3m,\;5-3m)
\]
is an upward reflection neighbor in \(M_{\{s_1\}}\) with \(q_w(y)=1\). It is the **only** eligible positive neighbor. Thus the near-miss hypothesis holds for the entire family, without settling §1.2 in general.

**Exact degree certificate.** Put \(L=(2-3m,2-3m,3-3m)\). For a valid affine window \(u\), Proposition 6.2 gives \(u\le w\) exactly when \(u_i\ge L_i\) for all \(i\). To see this, at prefix \(p\) put \(v_i=u_i-3[i>p]\). For threshold \(r+3j\), the rank count is \(\sum_i(h_i-j+1)_+\), where \(h_i=\lfloor(v_i-r)/3\rfloor\). The three heights have fixed sum, so comparison at all \(j\) is equivalent to comparing their minimum and maximum. Varying \(r\) over the three residues compares \(\min v\) and \(\max v\) themselves. For \(w\), the successive prefix minima are \(-1-3m,-3m,2-3m\), giving exactly the lower bounds \(L\). The common upper bound \(1+6m\) follows from those bounds, the window sum \(6\), and distinct residues.

Consequently, for each right reflection pair \(a<b\), the full degree contribution at \(u\) is the number of integers in
\[
\left\lceil\frac{L_a-u_b}{3}\right\rceil\le k\le
\left\lfloor\frac{u_a-L_b}{3}\right\rfloor .
\]
This counts the paper’s left reflection labels as well, by conjugation by \(u\). Summing the three counts and using \(\sum_i\lfloor(u_i-2)/3\rfloor=-1\) gives
\[
d_w(u)=6m+[u_3\equiv2\pmod3]\qquad(u\le w).
\]
The affine inversion length formula gives \(\ell(w)=6m,\ \ell(x)=6m-5,\ \ell(y)=6m-4\).

**Complete neighbor check.** Write \(K=2-3m\). A reflection at \(x\) is upward exactly when \((b+3k-a)(x_b+3k-x_a)>0\); its resulting window is eligible exactly when its first entry exceeds its second. Both \(x\) and \(w\) satisfy this descent test.

| Right pair | All admissible \(k\) at \(x\) | Eligible upward \(k:q\) | Ineligible upward \(k:q\) |
|---|---|---|---|
| \((1,2)\) | \(0,1\) | \(1:0\) | — |
| \((1,3)\) | \(K,\ldots,0\) | \(0:1\) | \(K:1\) |
| \((2,3)\) | \(K,\ldots,0\) | \(K:0\) | \(0:0\) |

The surviving left reflection swaps values \(x_1\) and \(x_3\), whose difference is \(9m-8>1\), so it is never simple. At \(m=2\), for example, \(w=(13,-4,-3)\), \(x=(-1,-2,9)\), and \(y=(9,-2,-1)\); the three pairwise degree contributions are \((2,5,5)\) at \(x\) and \((5,6,2)\) at \(y\). The full degrees are therefore \(12\) and \(13\) against \(\ell(w)=12\): the single eligible witness detects the defect exactly.
