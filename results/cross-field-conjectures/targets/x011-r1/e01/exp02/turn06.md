REPORT:

**No counterexample was found.** With the two receivers’ Helstrom readouts optimized independently, exact certificates ruled out simultaneous advantage for all 1,800 tested four-block encodings, for **every** qubit broadcasting channel. The evidence favors the proposed no-sharing inequality, but does not prove it for unrestricted encodings.

**An exact obstruction holds for every \(n\).** Write \(\epsilon_j=(-1)^{x_j-1}\), \(d_j=\mathbb E[\epsilon_j r_x]\), and let \(T_i\) be the linear part of receiver \(i\)’s marginal Bloch map. Equation (61) gives the independently optimized score
\[
S_i^\star=\frac12+\frac1{2n}\sum_j\|T_i d_j\|.
\]
For \(Q=(T_1^\top T_1+T_2^\top T_2)/2\), the two largest eigenvalues sum to at most one. Indeed, for perpendicular input axes \(e,f\), the Choi-state Pauli observables for the two output correlations anticommute. Hence \(\|T_1e\|^2+\|T_2f\|^2\le1\); swapping \(e,f\) and averaging gives the eigenvalue bound.

This rules out sharing whenever a symmetry group permutes the bit rows \(d_j\) transitively up to sign. To see why, put \(G=\sum_jd_jd_j^\top\) and \(\beta_n=2n(S_C-\tfrac12)=\mathbb E|\sum_j\epsilon_j|\). The mean of the two Helstrom norm sums is at most \(\sum_j\sqrt{d_j^\top Qd_j}\), whose square is bounded by
\[
n\,\mathrm{tr}(QG)\le n\max\{\lambda_{\max}(G),\mathrm{tr}(G)/2\}.
\]
Bessel’s inequality gives \(\mathrm{tr}(G)\le1\), and \(n/2\le\beta_n^2\). If the top eigenvalue of \(G\) is multiple, this suffices. If simple, its unit eigenvector \(z\) spans a symmetry-invariant line, so all \(|z^\top d_j|\) are equal. Consequently \(\sqrt{n\lambda_{\max}(G)}=\sum_j|z^\top d_j|\le\beta_n\), by choosing each bit’s sign to match \(z^\top d_j\). Thus even the **mean** receiver score cannot exceed \(S_C\) in this class.

**Explicit asymmetric check.** For \(n=4\), take encoding axes \((1,2,2),(1,-2,-2),(-1,2,-2),(-1,-2,2)\). Use the normalized signed sum as \(r_x\), or zero if it vanishes. In input–\(B_1\)–\(B_2\) order, let \(w=4|000\rangle+|011\rangle+|101\rangle+2|110\rangle\), \(w'=X^{\otimes3}w\), and \(J=(ww^\dagger+w'w'^\dagger)/22\). This is positive by construction; its output partial trace is \((\mathrm{diag}(17,5)+\mathrm{diag}(5,17))/22=I\). Each receiver uses the projectors \((I\pm\widehat{T_i d_j}\cdot\sigma)/2\). Exact evaluation gives
\[
S_1^\star=\frac12+\frac{\sqrt{8395}}{528},\qquad
S_2^\star=\frac12+\frac{\sqrt{2860}}{528}.
\]
Both fall below \(11/16=\tfrac12+99/528\), since \(2860<8395<99^2\).

The negative trend persisted near majority encodings: 100 tested majority-margin templates were certified for every block length \(m\ge1\) and every real even-parity seed in the tested frame. The remaining four-block search reduces to whether
\[
\mathbb E_\epsilon\left\|\sqrt Q\sum_{j=1}^4\epsilon_j u_j\right\|\le\frac32
\]
for arbitrary unit directions \(u_j\) and admissible \(Q\). All 800 tested rational direction tuples were certified, including nearly collinear ones. The inequality for arbitrary directions remains unproved; separate readout optimization produced no candidate violation.
