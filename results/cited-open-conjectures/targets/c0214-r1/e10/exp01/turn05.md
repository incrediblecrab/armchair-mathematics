REPORT: No counterexample. Both \(D_{\min}\) and \(D_{\max}\) were nonnegative on \([0,1]\) for every connected skew shifted shape of outer width at most 12. The two boundary sums passed separately; positivity did not rely on cancellation between them.

The deletion recurrence reproduced both logged seed kernels exactly. The exhaustive sweep covered **1,946,373 connected cores** after removing empty boundary rows, including **1,434,577 at width 12**. Every boundary sum had nonnegative Bernstein coefficients at its actual degree, so none required root isolation. At width 12, excluding the singleton, exactly 2,047 lower sums and 2,047 upper sums vanished identically. No connected kernel vanished.

An independent Bernstein computation found the unique width-12 minimum of \([t]\,|\mathrm{ShPP}_{\lambda/\mu}(t-1)|\) at the full staircase \(\lambda=(12,11,\ldots,1)\), \(\mu=\varnothing\). Writing \(y=1-x\), its exact certificate is
\[
D_{\min}=x^{10}y^{12}+2047x^{11}y^{11},\qquad
D_{\max}=2047x^{11}y^{11}+x^{12}y^{10}.
\]
Thus \(K=xD_{\min}+yD_{\max}=2048x^{11}y^{11}\), with integral \(256/2028117\).

This extends verification of the **paper’s conjecture in every degree through width 12**: every connected subinterval has positive linear coefficient, disconnected subintervals have zero linear coefficient, and \([t^j]Z^t=(\log Z)^j/j!\). Separate boundary positivity remains a promising explanation, not a proof at unrestricted width.
