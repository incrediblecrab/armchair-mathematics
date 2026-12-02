REPORT:
**The stated Schur-positivity conjecture is false.** For \(\lambda=(5,3,1)\) and \(\mu=(2,2,1^5)\), the exact coefficient is
\[
[s_\mu]P_\lambda(-t)=t^7-t^6.
\]
Both gaps of \(\lambda\) equal \(2\), and neither shape is a hook. The lowest nonzero coefficient is \(-1\). At \(t=\tfrac12\) the Schur coefficient is \(-1/128\), while at \(t=1\) it vanishes.

To reproduce the certificate, take the 20 partitions in the dominance interval \([\mu,\lambda]\) in decreasing lexicographic order. For each comparable pair, compute \(K_{\nu,\rho}(-t)=\sum_T(-t)^{\mathrm{ch}(T)}\) using §2.10. This enumerated 1,733 tableaux across 184 pairs, including the diagonal. Set \(c_\lambda=1\) and apply (1.6) as \(c_\rho=-\sum_{\rho<\nu\le\lambda}c_\nu K_{\nu,\rho}(-t)\). In the final sum for \(c_\mu\), grouping by \(\ell(\nu)=3,4,5,6,7\) gives degree-six contributions \(1,-1,0,1,-2\) and degree-seven contributions \(-2,3,-1,0,1\). These sum to \(-1\) and \(1\), respectively; all other degrees cancel.
