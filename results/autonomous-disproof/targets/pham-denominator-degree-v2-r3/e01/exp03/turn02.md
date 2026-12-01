REPORT:

The single-boundary cancellation mechanism is ruled out for all 378 pairs \(3\le a<b\le30\). In every case, \(\gcd_{\mathbb Q[x]}(E,1-F)=1\) and \(\deg F=a+b\), so the reduced denominator of the boundary function \(E/(1-F)\) has full degree. This includes all 137 pairs with \(\gcd(a-1,b-1)>1\).

To reproduce the test, start with weight \(1\) at \((1,0)\) and process \(b-1\) ones, a two, \(a-1\) ones, and a zero. At multiplicity \(m\), transfer from \((u,v)\) to \((v,r)\) for \(0\le r\le m\). The weight is \(1\) for \(r=0\) and \(\binom{u+v+r-1}{r}x^r\) for \(r>0\); no positive \(r\) is allowed when \(u+v=0\). The final weights at \((0,0)\) and \((1,0)\) are \(E\) and \(F\).

For the first prioritized pair, \((a,b)=(3,5)\), the exact result was
\[
\begin{aligned}
E&=1+x+2x^2+5x^3+13x^4+28x^5+44x^6+36x^7,\\
F&=x^4+11x^5+46x^6+104x^7+108x^8,\\
\gcd(E,1-F)&=1.
\end{aligned}
\]
No counterexample arose from this mechanism. The test does not rule out cancellation when the rooted functions are summed to form \(H_P\).
