REPORT:

**None of the 12 proposed cases is a counterexample.** For \(\lambda=(3s,1^s)\), \(\mu=(2^{2s})\), \(s\in\{4,5,6,8\}\), and \(k\in\{2,3,7\}\), the normalized coefficient \(A=[P_\mu(t)]J_\lambda(t^k,t)/(1-t)^{4s}\) had **4,950 positive coefficients in total, no negative coefficients, and no internal zeros**. In every case its support was exactly
\[
\left[k\!\left(\binom{2s}{2}+\binom{s}{2}\right),\;
      k\binom{3s}{2}+2\binom{2s}{2}\right]\cap\mathbb Z,
\]
with coefficient \(1\) at both endpoints. For example, at \((s,k)=(8,7)\) the support was \([1036,2172]\) and \([t^{1604}]A=46383570570935450617973823179117503\).

The scan used the **integral-form** Pieri recurrence. With \(q=t^k\), \(R_\nu=(q;q)_{|\nu|}Q_\nu[1/(1-q);t]\), and \(B_0=R_\mu\), each step used \(a=4s-j\), \(\nu_j=(2^{2s-j},1^j)\), and
\[
(1-q^a)B_j
=(1-q^a t^j)\!\prod_{h=2s-j+1}^{2s}(1-t^h)\,R_{\nu_j}
 -(1-t^j)B_{j-1}.
\]
Width-two horizontal-strip branching supplied \(R_\nu\). Every division, including the final division \(A=B_s/(1-t)^{4s}\), was verified by multiplication in \(\mathbb Z[t]\) before scanning all degrees. Thus the repeated Pieri subtraction produces no surviving negative coefficient at the specified sizes and slopes; the general conjecture remains open.
