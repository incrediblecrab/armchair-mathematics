REPORT:

**Rigidity holds at \(n=8207\): the zero vector is the only ternary solution of \(B\cdot a=H\cdot a=0\).** Combined with the reported bound \(\Delta(8206)\le3\), this proves \(\Delta(8207)\le3\). No counterexample was found.

The two rows modulo 8191 admitted exactly 5 choices of center and reflected pair sums, splitting into 6,599 ternary prefixes. Modulo 4099, the only admissible difference vector was \(D=(0,0,0,0,0)\), leaving 239 linked prefixes. Both mod-2 rows reduced these to the predicted 19 seeds. The join at 4093 eliminated all 16 nonzero antisymmetric seeds. For the two constant-prefix seeds, the joins through 8161 forced \(a_0,\ldots,a_{46}\) to have the same sign and \(a_{4093},\ldots,a_{4103}=0\).

The remaining search was exhaustive. For the zero seed, \(t\) was the first nonzero index, normalized to \(a_t=1\). For the constant-prefix seed, the initial sign was normalized to \(+1\), and \(t\) was the first deviation from \(+1\). The table counts **branches**, not vectors. The strip tests used \(H\bmod547\) and \(B\bmod283\); each descending-prime join enforced both rows.

| Seed | Range of \(t\) | Strip exclusion | Join 1 | Join 2 | Join 3 | Join 4 | Integer exclusion |
|---|---:|---:|---:|---:|---:|---:|---:|
| Zero | 17–4098 | 11 | 3,696 | 265 | 92 | 14 | 4 |
| Constant prefix | 47–4092 | 2,997 | 944 | 74 | 27 | 4 | 0 |

The four integer-check branches had 22 complete vectors; none gave \((B\cdot a,H\cdot a)=(0,0)\). The constant-prefix case with **no** deviation gave \(B\cdot a=\binom{8206}{4092}>0\). One large intermediate search, the zero-seed branch \(t=2585\), had exactly \(19{,}760{,}421\to37{,}601\to11\to0\) survivors at primes \(5591,5581,5573,5569\).

To connect rigidity to the paper’s degree definition, suppose a nonconstant profile had deficit at least four. Its vanishing constant and centered-square moments force both folded rows to vanish for \(a_k=F(k)-F(8207-k)\). Rigidity gives \(a=0\), so interpolation makes \(q_F\) even about \(8207/2\). Its degree is therefore at most **8202**, not merely 8203. Deleting the duplicated endpoint preserves nonconstancy, contradicting the degree lower bound \(8206-3=8203\) at \(n=8206\). This closes the reported gap through 8211, not the universal conjecture.
