REPORT:

**The hypothesis holds with \(C=12\), using natural logarithms.** In fact, \(D(m,n,d)>0\) for \(d\ge3\) and \(n\ge m\ge12d^3\log(d+1)\). Below this cone, all 65,191 exact coefficients tested near width thresholds were positive. No counterexample to Conjecture 1.3 was found; the cone does not settle the full conjecture.

**Exact computation.** I used Gessel’s determinant to compute \(u_k(s)\) for \(k\le20,\ s\le385\), then used \(P_{s,k}=u_k(s)-u_{k-1}(s)\) in the coefficient convolution. Write \(H_s(a)=a_{s-1}a_{s+1}-a_s^2\). The first center after the last nonpositive \(H_s(P_{\bullet,k})\) through \(s=384\) was \(2k+1\) for \(2\le k\le9\), and \(2k\) for \(10\le k\le20\). For widths \(2,\ldots,9\), the permanent moment-test centers were respectively \(5,11,27,55,97,156,235,338\); none was found through 383 for the larger widths.

For each width I tested \(d\in\{k+1,2k\}\) with \(d\le21\), taking \(m\) within two of either center and \(m\le n\le384\). This gave 200 distinct \((m,d)\) and **65,191 positive coefficients**, including 24,790 with \(n\ge257\). The least was \(D(3,3,4)=4\). One exact example shows why testing the full coefficient matters:
\[
H_{16}(P_{\bullet,8})=-416597907990534238125,\qquad
D(16,16,16)=107018837656755771250621.
\]

**Uniform certificate.** Fix \(k\ge2\). Let \(X=|\operatorname{tr}U(k)|^2\) for Haar \(U(k)\), and let \(Y\) be the independent width-\((k-1)\) version. Their moments are \(A_s=u_k(s)\) and \(B_s=u_{k-1}(s)\): Weyl integration of \(\exp(z(\operatorname{tr}U+\overline{\operatorname{tr}U}))\) gives Gessel’s determinant, while phase invariance gives coefficient \(\mathbb E[X^s]/(s!)^2\).

Put \(w=1/(8k^2)\). For the high-trace event, require one eigenangle in each interval
\[
I_j=[(2j-k)w,(2j-k+1)w],\qquad 0\le j<k.
\]
For the low-trace event, use the same intervals but shift the rightmost by \(\theta=\arccos(1-3k/(8(k-1)))\). In either event the angular gaps are at least \(w\) and the span is less than \(\pi\). Thus every pairwise chord is at least \(2w/\pi\). In the Weyl density the \(k!\) interval assignments cancel the \(1/k!\); since both \(w/(2\pi)\) and \(2w/\pi\) exceed \(1/(64k^2)\), **each event has probability at least** \(p=(64k^2)^{-k^2}\).

The reference traces are \(k\) and \(k-1+e^{i\theta}\), with squared moduli \(k^2\) and \(k^2-3k/4\). Each angle moves by at most \(kw\) from its reference, so the trace moves by at most \(1/8\) and its squared modulus by at most \(k/4\). Hence the high and low values of \(X\) lie respectively in \([k^2-k/4,k^2]\) and \([k^2-k,k^2-k/2]\).

Now \(H_s(A-B)=H_s(A)+H_s(B)-M_s\), where \(H_s(B)\ge0\) and
\[
M_s=\mathbb E[(XY)^{s-1}(X-Y)^2]\le k^4L^{s-1},\qquad L=k^2(k-1)^2.
\]
For an independent copy \(X'\), \(H_s(A)=\tfrac12\mathbb E[(XX')^{s-1}(X-X')^2]\). Restrict to opposite boxes in either order. The gap is at least \(k/4\), and \(XX'/L\ge(4k-1)/(4(k-1))\). Thus strict width log-convexity follows from the exact inequality
\[
\left(\frac{4k-1}{4(k-1)}\right)^{s-1}>16k^2(64k^2)^{2k^2}.
\]
For example, the first certified \(s\) is \(88,2183,10530,209976\) for \(k=2,5,8,20\), respectively. Uniformly, the logarithm of the base exceeds \(3/(4k)\), and the log of the right side is at most \(9k^2\log(k+2)\), since \(64k^2\le(k+2)^4\). So \(s-1\ge12k^3\log(k+2)\) suffices.

**Passage to \(D\).** For \(i+j=d\) with \(i,j\ge1\), put \(F(r)=P_{r,i}P_{m+n-r,j}\). In the stated cone, every center \(m\le r\le n\) clears the width bound for both factors, since \(i,j\le d-1\); width one is constant. Thus \(F\) is positive and log-convex on \([m-1,n+1]\), strictly so if \(d\ge3\). Its successive differences are therefore increasing, giving
\[
F(m-1)+F(n+1)-F(m)-F(n)>0\qquad(d\ge3).
\]
Summing over ordered splits and dividing by two gives exactly \(D(m,n,d)\) by reflection. Degrees \(0,1,2\) vanish in the cone.
