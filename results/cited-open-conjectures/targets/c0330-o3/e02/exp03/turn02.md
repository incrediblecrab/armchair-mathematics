REPORT:

**No counterexample exists in the specified three-layer family.** I tested all \(2^{21}\) distance masks for each \(h\). In four of the five parameter cases, every graph below the conjectured value failed a necessary condition for saturation. In the fifth, exactly six target-free graphs passed that condition, and all six failed a single-edge repair.

| \(h\) | \(s\) | Conjectured value | Effective edge cap | Masks below conjecture | Pass common-clique test | Of these, target-free | Saturated below conjecture |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 6 | 4 | 75 | 72 | 913,780 | 0 | 0 | 0 |
| 7 | 4 | 90 | 84 | 498,457 | 0 | 0 | 0 |
| 7 | 5 | 105 | 98 | 929,872 | 0 | 0 | 0 |
| 7 | 6 | 119 | 112 | 1,395,619 | 0 | 0 | 0 |
| 7 | 7 | 132 | 126 | 1,765,496 | 24 | 6 | 0 |

The common-clique test requires \(N_G(u)\cap N_G(v)\) to contain a \(K_s\) for every missing edge \(uv\). This is necessary because every edge of \(K_s\vee P_7\) lies in a \(K_{s+2}\): if adding \(uv\) creates the first target, the other \(s\) vertices of such a clique were already common neighbors. I tested one pair per missing-edge orbit under simultaneous rotations and reflection.

**The 24 survivors admit a direct check.** Each has one universal \(K_7\) layer. On the other two layers there are either no edges (3 masks), the matching between equal indices (3 masks), or one within-layer distance orbit (18 masks). These account for all 24. A within-layer distance orbit is a \(C_7\), so those 18 graphs already contain \(K_7\vee P_7\).

For each of the remaining six, add the missing edge between indices 0 and 1 in the same peripheral layer. After this repair every peripheral vertex has degree at most 9, whereas a center needs degree 13. The universal layer is therefore the only possible center. Outside it, the largest path has order 2 in the edgeless case and order 4 in the matching case. Neither repair creates the target.

This rules out the hypothesis for both tested layer sizes with the stated symmetry; it does not settle the conjecture for unrestricted hosts.
