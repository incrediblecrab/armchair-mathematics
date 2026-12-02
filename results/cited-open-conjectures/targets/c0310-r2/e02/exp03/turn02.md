REPORT:
**No counterexample was found. All 144 weighted residue sums were strictly positive.** The negative-residue hypothesis is ruled out for the nine prescribed parameter choices. This is consistent with the conjecture, but a positive residue sum can still contain a negative ordinary coefficient.

For each prescribed minor \(F_m\), I computed \(\det[C_{i+j}(v,z)]\) by division-free Berkowitz elimination in \(\mathbb Z[z]/(z^{16}-1)\), using \(C_n(v,z)=\prod_{h=1}^n(hv+(n+1-h)z)\). If \(c_k=[t^k]F_m(1,t)\), the resulting coefficient at \(z^\ell\) is exactly \(R_\ell=\sum_{k\equiv\ell\pmod{16}}c_kv^{D-k}\).

Each table entry gives the minimizing residue \(\ell\) and the exact integer \(\lfloor10^6R_\ell/\overline R\rfloor\), where \(\overline R=F_m(v,1)/16\).

| \(m\) | Degree \(D\) | \(v=1\) | \(v=2\) | \(v=4\) |
|---:|---:|---:|---:|---:|
| 6 | 204 | (14, 871512) | (6, 854759) | (0, 793862) |
| 8 | 368 | (0, 985177) | (5, 981628) | (13, 964880) |
| 10 | 580 | (10, 999079) | (6, 998676) | (8, 996465) |

The smallest residue sum relative to its mean was at \(m=6,v=4,\ell=0\): it was at least \(79.3862\%\) of the mean. At \(m=10\), every residue sum was within \(0.36\%\) of its mean. Direct integer determinants at \(z=1,-1\) confirmed the total and alternating sums. In particular, \(F_m(1,-1)<0\) for \(m=6,10\) means the odd classes outweigh the even classes—not that any class is negative.
