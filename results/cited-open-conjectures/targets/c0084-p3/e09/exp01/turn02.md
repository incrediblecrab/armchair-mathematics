REPORT:

No counterexample. For the three-leaf \(E_6\) top, **all 288 zero-defect maximal starts** \(x\) had zero defect throughout \([x,w]\), including at nonmaximal vertices. The same held for all 360 zero-defect starts across the three controls. No case needed an eligible neighbor to detect a witness.

Using the chain \(1-2-3-4-5\) with \(6\) attached to \(3\), each row takes \(u=s_3\prod_{i\in B}s_i\), \(w=w_0u\), and \(J=S\setminus B\).

| \(B\) | \(\ell(w)\) | \(\lvert I_w\rvert\) | Starts \(x\in I_w\cap M_J\) | Zero-defect starts | Zero starts with a positive witness |
|---|---:|---:|---:|---:|---:|
| \(\{2,4,6\}\) | 32 | 49,608 | 6,201 | 288 | 0 |
| \(\{2,4\}\) | 33 | 50,616 | 2,109 | 144 | 0 |
| \(\{2,6\}\) | 33 | 49,968 | 1,041 | 108 | 0 |
| \(\{4,6\}\) | 33 | 49,968 | 1,041 | 108 | 0 |

**The proposed overlap occurs, but it does not produce the required interval.** All three \(F_i(b)\) shared a reflection at 72 of the 288 zero starts and at 198 of the 5,913 positive starts. For example, writing a digit string for a product of simple reflections and labeling reflections by positive roots:

- At \(b=3642\), \(F_i(b)=\{\alpha_3,\alpha_3+\alpha_i\}\) for \(i=2,4,6\). The union has size four, so \(d_w(w_0b)=32\) and \(q_w(w_0b)=0\).
- At \(b=34236342\), all three sets equal \(\{\alpha_2+2\alpha_3+\alpha_4+\alpha_6\}\). Thus \(d_w(w_0b)=35\) and \(q_w(w_0b)=3\). Each two-leaf control already has defect \(2\) at this same vertex.

The computation independently built each \(I_w\) by reduced-word subwords and counted all 36 left reflections; the degrees agreed with the excluded-union formula at every interval vertex. Positive witnesses were propagated along all Bruhat covers before imposing maximality on starts. This rules out the proposed four tops, not the general assertion.
