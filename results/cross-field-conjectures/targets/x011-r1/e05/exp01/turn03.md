REPORT:

**Interior anisotropy escapes both upper bounds at \(n=4\) and \(n=6\).** At each point below, the strict Jensen filter passes and the optimized \(R\) exceeds the classical threshold \(\beta\) at the **same** \((\ell,u)\). This certifies a gap in the proposed bound, not a RAC counterexample.

| \(n\) | \(\ell\) | \(u\) | \(\tau_*\) | Jensen bound squared | \(R^2\) | \(\beta^2\) | \(R^2-\beta^2\) |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 4 | \(7/2\) | \(16/245\) | \(9/14\) | \(577/174\) | \(145/64\) | \(9/4\) | \(1/64\) |
| 6 | \(11/2\) | \(167/41745\) | \(169/330\) | \(229681/41912\) | \(3565/1014\) | \(225/64\) | \(5/32448\) |

Both points belong to an exact family. Set \(0<h\le 1/2\), \(k=n-1\), \(r=1-h\), and \(\ell=n-h\). The smallest atom is \(h\), with weight \(p=3/8\) for \(n=4\) or \(5/16\) for \(n=6\); the next atom is \(2-h\). Set
\[
D=n-\ell^2/n,\quad B=ph^2,\quad C=\beta-ph,\quad
\tau_*=(D-B)/C,\quad u=(p\tau_*^2-B)/D.
\]
Exact univariate root counts certified \(h<\tau_*<2-h\), \(0<u<1\), and strict passage of both Jensen inequalities throughout this interval. Thus precisely one atom is active. At this interior stationary point,
\[
R^2-\beta^2=\frac{p(D-\beta h)^2}{D-B}>0.
\]
The table takes \(h=1/2\); direct summation over the original atoms gives the same \(R^2\). The excess tends to zero linearly as \(h\downarrow0\), with slope \(3/64\) for \(n=4\) and \(5/2048\) for \(n=6\).

The hypothesis is confirmed **for the relaxation only**: Jensen and \(R\) alone cannot certify either base case. Neither crossing supplies states, a channel, or POVMs attaining it, so neither refutes the proposed no-sharing statement.
