REPORT:

**No counterexample among the four actions.** Both quadratic-refinement actions of \(\mathrm{Sp}_6(4)\) and both of \(\mathrm{Sp}_8(4)\) have derangement proportions strictly between \(399/1000\) and \(2/5\), above \(89/325\). The \(\mathrm{Sp}_4(4)\) minus-target control reproduced \(23063/57600\).

| Group | Target sign | Degree | Exact \(\delta=D/|G|\) | \(325D-89|G|\) |
|---|:---:|---:|---:|---:|
| \(\mathrm{Sp}_6(4)\) | \(+\) | 2,080 | \(813908029/2036736000\) | \(167833220536800\) |
| \(\mathrm{Sp}_6(4)\) | \(-\) | 2,016 | \(788862437/1974067200\) | \(167831687348000\) |
| \(\mathrm{Sp}_8(4)\) | \(+\) | 32,896 | \(3373563881120753/8442058899456000\) | \(180206755685843937024000\) |
| \(\mathrm{Sp}_8(4)\) | \(-\) | 32,640 | \(428455739897276033/1072174328709120000\) | \(180206756069700462341200\) |

**Counting certificate.** For each target sign, take a refinement \(Q\) of the opposite sign and \(H=O(Q)\). Let \(N_k\) count the \(h\in H\) whose fixed space \(F\) has dimension \(k\) and satisfies \(Q|_F=0\). Every symplectic element fixes a refinement. Once \(Q\) is fixed, the fixed refinements are \(Q+B(-,v)^2\) for \(v\in F\); their sign differs from that of \(Q\) exactly when \(\operatorname{Tr}_{4/2}Q(v)=1\). If \(Q|_F\ne0\), scaling a vector in \(F\) realizes trace one. Thus a target derangement counted by \(N_k\) fixes exactly \(4^k\) opposite-sign refinements, giving \(\delta=|H|^{-1}\sum_k N_k/4^k\).

The computation obtained \(N_k\) by Möbius inversion on the subspace lattice. At rank three, the vectors \((N_0,N_1,N_2,N_3)\) were \((751058944,250348800,4190160,0)\) for target \(+\) and \((727949312,242645760,4026960,0)\) for target \(-\). The signs were counted separately, not averaged. Increasing the rank to four leaves both proportions near \(0.3996\): the proposed cases are ruled out, without settling the universal bound.
