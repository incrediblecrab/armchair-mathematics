REPORT: No explicit \(\kappa>0\) was proved. The strongest verified unconditional `answer` remains \(\kappa=0\); this is not an optimality claim.

Two `sorry`-free Lean lemmas compiled. `gaussian_packet_integral_jets` proves that if \(J_0(t,\cdot)\) is a.e. strongly measurable, \(\partial_t J_j=J_{j+1}\) for \(j<k\), and \(|J_j(t,v)|\le C_j e^{-v^2}\) for \(j\le k\) on an open parameter set, then \(\partial_t^j\int J_0(t,v)\,dv=\int J_j(t,v)\,dv\), with norm at most \(C_j\sqrt\pi\). `scaled_offdiagonal_packet_bound` proves, under its derivative hypotheses on \([1,2]\), that
\[
\left|T\int_1^2 W_0(x)P_0(x)e^{i\xi x}\,dx\right|
\le 4^{48}AB\,T^{-3}.
\]
It uses \(0<T\le(2|\xi|)^4\), bounds \(|W_j|\le A\) and \(|P_j|\le BT^8\) through order 48, and vanishing of the cutoff derivatives through order 47 at both endpoints.

The next step is to verify these hypotheses for the rescaled Mellin packet with \(\xi=T\log(hm/kn)\), with \(A,B\) uniform over the truncated off-diagonal tuples, and then sum the per-tuple bound. Neither lemma bounds the full mollified zeta moment: the tails, dual sum, and cross term remain uncontrolled. A contour inequality converting that moment into a positive proportion of **simple** critical-line zeros also remains unproved.
