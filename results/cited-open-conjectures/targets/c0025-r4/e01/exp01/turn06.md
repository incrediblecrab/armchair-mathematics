REPORT:

**None of the seven coset actions is a counterexample.** Four derangement proportions were computed exactly. For the three Fischer actions, exact lower bounds suffice to make \(325D-89|G|\) positive, although the full derangement counts were not obtained.

| \(G\) | \(H\) | Degree | \(D\) | \(\delta\) | \(325D-89|G|\) |
|---|---|---:|---:|---:|---:|
| HS | \(M_{22}\) | 100 | 22,562,694 | \(16279/32000\) | 3,385,547,550 |
| McL | \(M_{22}\) | 2,025 | 423,087,104 | \(300488/637875\) | 57,569,916,800 |
| \(\mathrm{Co}_2\) | \(M_{23}\) | 4,147,200 | 28,781,154,307,829 | \(16251357599/23887872000\) | 5,588,692,653,276,425 |
| \(\mathrm{Co}_3\) | \(M_{23}\) | 48,600 | 307,539,416,954 | \(86826487/139968000\) | 55,827,078,126,050 |
| \(\mathrm{Fi}_{22}\) | \(2.\mathrm U_6(2)\) | 3,510 | — | \(\ge 3927417392599/11803240088640\) | \(>73|G|/4\) |
| \(\mathrm{Fi}_{23}\) | \(2.\mathrm{Fi}_{22}\) | 31,671 | — | \(\ge 47/156\) | \(\ge 107|G|/12\) |
| \(\mathrm{Fi}_{24}'\) | \(\mathrm{Fi}_{23}\) | 306,936 | — | \(\ge 133/468\) | \(\ge 121|G|/36\) |

**Counting certificate.** If \(f(h)\) is the number of fixed cosets of \(h\in H\), then
\[
\delta=1-\frac1{|H|}\sum_{h\in H}\frac1{f(h)}.
\]
Indeed, each nonderangement \(g\) occurs in the stabilizers of exactly \(f(g)\) points. The first four rows use this identity with fixed-point counts from the Higman–Sims graph and the Leech lattice actions. The smallest of those four proportions is McL’s, about \(0.471\).

**Fischer bounds.** Write \(f(h)=1+k+b\), where \(k,b\) count fixed commuting and noncommuting neighbors of the base transposition. For \(\mathrm{Fi}_{22}\), \(k\) counts fixed isotropic lines. The unitary class computation gave the displayed bound by averaging \(k/(1+k)\). Even the coarser count suffices: exactly \(11{,}819{,}188{,}224\) of the \(27{,}590{,}492{,}160\) elements of \(\mathrm{SU}_6(2)\) had \(k=0\), so \(\delta\ge \Pr(k>0)/2>89/325\).

The last run stopped because it used the full unitary group order for the special unitary group, inflating \(|\mathrm{Fi}_{22}|\) by three. The last two rows are deductions with the corrected order, not output from that run:

- In each row, the action on commuting neighbors is the preceding Fischer action. It has rank three. Counting fixed points in that action gives \(\mathbb E_H[k/(1+k)]=\mathbb E_B[1/(1+k)]\ge 1/4\), where \(B\) is its point stabilizer and \(\mathbb E_B[k]=3\). An element with \(k=0,b=2\) contributes an additional \(2/3\) beyond this baseline.
- For \(\mathrm{Fi}_{23}\), let \(P\) have order 13 in \(H=2.\mathrm{Fi}_{22}\). The ATLAS centralizer \(C_{\mathrm{Fi}_{22}}(P)=P\) (identifying \(P\) with its image) and Sylow’s congruence give normalizer orders 78 in \(\mathrm{Fi}_{22}\) and 156 in \(H\). Thus elements of order 13 have proportion \(12/156=1/13\) in \(H\). They fix no commuting neighbor since \(13\nmid |2.\mathrm U_6(2)|\). On the noncommuting suborbit, the number of points fixed by \(P\) divides \(156/13=12\) by the Sylow normalizer formula, and is \(28160\equiv2\pmod{13}\). Hence it is exactly two. This gives \(1/4+(2/3)(1/13)=47/156\).
- For \(\mathrm{Fi}_{24}'\), those three transpositions fixed by \(P\) in the preceding action form a line generating \(S_3\), which centralizes \(P\) and permutes the line transitively. Consequently \(C_{\mathrm{Fi}_{23}}(P)=P\times S_3\) and \(|N_{\mathrm{Fi}_{23}}(P)|=3\cdot156=468\). There are 24 elements of order 39 per \(P\), a proportion \(24/468=2/39\) in \(\mathrm{Fi}_{23}\). They fix no commuting neighbor since \(2.\mathrm{Fi}_{22}\) has no element of order 39. On the noncommuting suborbit, the number of points fixed by \(P\) divides \(468/13=36\) and is \(275264\equiv2\pmod{13}\); the only such divisor is two. An element of order 39 containing \(P\) in its cyclic subgroup fixes both points because its order is odd. This gives \(1/4+(2/3)(2/39)=133/468\).

Two explicit omitted-class pairs are \(13A,13B\) in \(\mathrm{Fi}_{22}\), each of size \(|\mathrm{Fi}_{22}|/13\), and \(39A,39B\) in \(\mathrm{Fi}_{23}\), each of size \(|\mathrm{Fi}_{23}|/39\). Complete ordinary-class omission lists were not computed. The seven-action counterexample hypothesis is ruled out; the universal statement remains undecided.
