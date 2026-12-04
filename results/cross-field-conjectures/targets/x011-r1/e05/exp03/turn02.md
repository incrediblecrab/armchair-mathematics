REPORT:
**All 13,104 protocols in the specified \(n=6\) grid give both receivers strictly less than the classical score \(21/32\).** The unique best choice was \(\delta=1/128\), \(q=16383/16384\), with
\[
W=\{(-2,0),(0,-1),(0,0),(0,2),(1,-1),(1,0)\}.
\]

The exact certificate uses \(H=10^{18}\). For each protocol and each of the 32 antipodal sign representatives, integer square roots gave \(k_s\) satisfying \(k_s^2\le H^2h_s<(k_s+1)^2\). The largest \(\sum_s k_s\) on the grid was \(N=59\,989\,808\,605\,479\,597\,229\). Thus
\[
\frac{N}{32H}\le F_{\max}<\frac{N+32}{32H}<\frac{15}{8}.
\]
The two marginals are identical, and their affine translation cancels on averaging the input signs in Eq. (61), so \(S_1=S_2=\tfrac12+F/12\). Even the best common score falls short of \(21/32\) by **more than** \(3\,397\,131\,506\,800\,913/(128\cdot10^{18})\).

The best score increased at every step as \(\delta\) decreased from \(1/4\) to \(1/128\), but never crossed the threshold. This excludes the specified finite family, not other \(n=6\) protocols or the general possibility of sharing.
