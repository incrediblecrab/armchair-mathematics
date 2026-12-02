REPORT:

**No counterexample.** For every \(k=3^j\), \(j\ge0\), the proposed \(f_k=x^{4k}+x^k+1\) is coprime to \(S_k=\Phi_{15k}+\Phi_q\) over \(\mathbb Q\). This rules out even a proper factor of \(f_k\), but does not establish irreducibility of the non-cyclotomic part of \(S_k\).

The uniform certificate is an exact remainder. For \(g(y)=y^4+y+1\),
\[
\Phi_{15}(y)\bmod g(y)=2(y^3+1).
\]
Since \(\Phi_{15k}(x)=\Phi_{15}(x^k)\), modulo \(2\) we have \(f_k\mid\Phi_{15k}\mid x^{15k}-1\). But \(\Phi_q\) is coprime to \(x^{15k}-1\) modulo \(2\): \(\gcd(q,15k)=1\), and \(\Phi_q(1)=q\) is odd. Thus \(\gcd(f_k,S_k)=1\) modulo \(2\), which certifies coprimality over \(\mathbb Q\) because \(f_k\) is monic.

The proposed resultant growth also holds. Let \(C\) represent multiplication by \(y\) on \(\mathbb Q[y]/(g)\). Raising primitive \(q\)-th roots to the \(k\)-th power permutes them, so the exact resultant is
\[
R_q=|\operatorname{Res}(f_k,\Phi_q)|=\frac{\det(C^q-I)}{g(1)}=\frac{\det(C^q-I)}3.
\]
This gives \(R_{11}=23\) at \(k=1\), \(R_{29}=5801\) at \(k=3\), and \(R_{677}\equiv2\pmod5\) at \(k=81\), where \((n,m)=(1215,677)\).

In fact \(R_q>1\) already for every \(q\) in the family, not just for \(k\ge27\). The two conjugate root pairs of \(g\) have moduli \(r,r^{-1}\), with \(1<r<2\). Exact reduction gives \(y^{11}\equiv y^3-y^2-3y-2\pmod g\), hence \(\operatorname{tr}(C^{11})=-11\) and \(r^{11}+r^{-11}\ge11/2\). For \(q\ge11\), the product formula therefore gives
\[
R_q\ge\frac{(r^q+r^{-q}-2)^2}{3}\ge\frac{49}{12}>1.
\]
It also bounds \(3R_q/r^{2q}\) between \((1-r^{-q})^4\) and \((1+r^{-q})^4\). Since \(r^{11}>5\), this yields \(\left|\log R_q-2(q-1)\log r\right|<\log 8\). The roots approach the unit circle as proposed, but the resultant obstruction persists.
