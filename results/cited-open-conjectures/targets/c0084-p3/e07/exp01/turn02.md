REPORT:
No counterexample. Across all **36 ordered Dynkin edges** in \(E_6,E_7,E_8\), none of the **4,715 zero-defect starts** had a positive-defect witness anywhere in \([x,w]\). For these tops \(w=w_0s_i s_j\), checking \(x\) alone sufficed; the upward-neighbor test was never needed.

| Type | Ordered tops | Pairs \(x\le w\) in \(M_K\) | Zero-defect starts | Zero starts with a positive witness |
|---|---:|---:|---:|---:|
| \(E_6\) | 10 | 3,066 | 435 | 0 |
| \(E_7\) | 12 | 44,455 | 1,169 | 0 |
| \(E_8\) | 14 | 2,227,409 | 3,111 | 0 |

For each orientation, \(K=S\setminus\{j\}\). Writing \(x=w_0b\) and \(F=W_{S\setminus\{i\}}\lambda_j\), I computed the full-interval defect as \(2-\#\{t\in T:t b\lambda_j\in F\}\), using all 36, 63, or 120 reflections. I propagated positive witnesses along all covers in the order-reversed quotient. This also accounts for witnesses outside \(M_K\): lifting a witness to its maximal coset representative preserves its defect and keeps it in \([x,w]\) by Lemma 6.1 and order-preserving projection.

In \(E_6\), the face test agreed with direct Bruhat subword membership in all **518,400** comparisons, and direct reflection counts agreed on all **497,280** in-interval degrees. The adjacent length-two family is exhausted as proposed; the result supports the assertion but does not prove it in general.
