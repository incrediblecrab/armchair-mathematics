REPORT:
**No counterexample occurs in the 5,250 prescribed profiles on \(PG(3,3)\).** Exactly 627 are combinatorially nef, and 624 of those are big. The minimum \(Q=-\chi_M([L_D^{-1}])\) is **0** among all big nef profiles and **55** among those with a negative coefficient.

Parameters below are ordered as \((u;v_1,v_2,v_3,v_4;s,t)\). The groups overlap.

| Big nef profiles | Count | Minimum \(Q\) | An attaining profile | \(V\) |
|---|---:|---:|---|---:|
| All | 624 | 0 | \((0;0,0,0,0;0,1)\) | 1 |
| Any negative coefficient | 222 | 55 | \((0;1,1,1,1;-1,0)\) | 156 |
| Some \(v_i<0\) | 168 | 64 | \((1;-1,0,0,0;1,0)\) | 51 |
| Both signs among the \(v_i\) | 150 | 136 | \((1;-1,0,0,1;1,0)\) | 249 |

**Every apparent counterexample fails a necessary nef inequality.** Of 3,503 profiles with \(V>0\), 570 had \(Q<0\). Testing rank-two intervals in order, 491 first failed \([\varnothing,L]\), 76 first failed \([p,H]\), and the remaining three failed \([L,E]\). Conversely, the only nef profiles with \(Q<0\) were \(0,f_{S_4},2f_{S_4}\), up to coordinate permutation. Their scores were \(-1,-3,-8\), respectively, but all three had **exactly zero volume**.

For the positive nef certificates, set \(q_i=\max(0,-v_i)\) and \(k=\max(0,-s)\). Throughout the scan, passing the rank-two cuts was equivalent to
\[
u-\sum_iq_i\ge0,\qquad v_i+q_i-k\ge0\ \ (\forall i),\qquad s+k-\sum_iq_i\ge0,\qquad t\ge0.
\]
These are the residual coefficients of \(f_E,f_{S_i},g,\mathbf1_{F=E}\) after subtracting \(q_i\) copies of \(f_E-f_{S_i}+g\) for each \(i\) and \(k\) copies of \(\sum_i f_{S_i}-g\). Exact rational mass witnesses were checked on **all 1,981 strict flat intervals** for each generator type, so sufficiency does not rest on local cuts alone.

Independent threefold HRR agreed with the cubic scores on all 5,250 profiles, including the control \((V,Q)=(27,60)\). The signed-mixture hypothesis is exhausted in the stated box: it supports Conjecture 1.2 there but does not settle it in general.
