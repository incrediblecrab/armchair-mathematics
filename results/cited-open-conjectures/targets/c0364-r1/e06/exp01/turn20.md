REPORT:

**No counterexample was found.** The computations support the hypothesis but do not prove it. In the remaining Horn-strict rank-eight region—total wall cost at most 13, each side at most 9—all **638,871 ordered gap patterns** admit a certificate that the real hive fiber has dimension at least three. Thus the planar-interior case is ruled out here: finding even one boundary with exactly three integer hives would disprove both proposed stretching laws.

Two size-independent exclusions narrow that search. Write \(\delta_r=\sum_{i=1}^r(\lambda_i+\mu_i-\nu_i)\) and let \(\eta\) be the minimum slack among the 8,499 proper coefficient-one Horn inequalities.

| Condition in the remaining region | Exact result |
|---|---|
| \(\eta\ge 11\) | At least four integer hives for every gap pattern. Four-hive seed and margin certificates covered 638,859 patterns; independently checked displacement proofs covered the last 12, even at smaller positive margins. |
| Every \(\delta_r\in\{1,2,3\}\) | At least **five** integer hives. All 2,187 ordered deficit profiles were excluded for counts at most four, with independently checked propositional proofs and no bound on input gap magnitudes. |
| \(\delta_1=\cdots=\delta_7=t\ge1\) | At least four integer hives for arbitrary \(t\). At \(t=1\), the exact minimum is **12**. |

The minimum 12 is attained at
\[
(\lambda,\mu,\nu)=
\big((4,3,3,2,2,1,1,0),\ (4,3,2,2,2,2,1,0),\ (7,6,5,4,4,3,2,1)\big).
\]
Its wall costs are \((3,6,1)\) and \(\eta=1\). For a reproducible count, after skew row \(j\le7\) exactly one copy of a letter \(m_j\le j\) is missing from the prescribed content of letters \(1,\ldots,j\). Start with \(m_1=1\); for \(j=2,\ldots,7\), bit \(j-2\) either switches the missing letter to \(j\) or, if unset, keeps \(m_{j-1}\). This determines the tableau. Of the 64 masks, exactly `0, 1, 16, 17, 28, 29, 31, 48, 49, 60, 61, 63` satisfy the hive inequalities.

**What remains open:** a counterexample in this region must have \(1\le\eta\le10\), nonconstant prefix deficits, and at least one \(\delta_r\ge4\). The checked prefix proofs and final two mask-class proofs were written to the sandbox audit directories `hive8prefix3_qmhocj47` and `hive8kernel_v6ayl0ov`, respectively. There is no global infeasibility certificate.
