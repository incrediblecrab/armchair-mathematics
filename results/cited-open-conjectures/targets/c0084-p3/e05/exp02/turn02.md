REPORT:

**None of the five \(E_6\) braid tops is a counterexample.** Across all 243,492 pairs \((x,w)\) with \(x\le w\), there were 30,948 zero-defect starts. Not one had a positive-defect witness anywhere in \([x,w]\). Thus for these tops, positive defect somewhere above \(x\) already forces \(q_w(x)>0\), for every admissible \(J\).

The counts below are **per top**, using the chain \(1-2-3-4-5\) with \(6\) attached to \(3\), and \(w=w_0s_is_js_i\).

| Edge \(i-j\) | \(\lvert I_w\rvert\) | \(q=0\) | \(q=1\) | \(q=2\) | \(q=3\) | Zero starts with a positive witness above |
|---|---:|---:|---:|---:|---:|---:|
| \(1-2\) or \(4-5\) | 46,200 | 12,000 | 16,200 | 13,200 | 4,800 | 0 |
| \(2-3\) or \(3-4\) | 50,688 | 2,016 | 5,040 | 9,648 | 33,984 | 0 |
| \(3-6\) | 49,716 | 2,916 | 8,172 | 16,380 | 22,248 | 0 |

For each top, the braid-subsequence membership test agreed on all 51,840 elements with a separate enumeration of the subword products of a reduced word for \(w\). Degrees counted **all 36 reflections**, including noncovers, with \(q_w=d_w-33\). To test for distant witnesses directly, the computation marked every positive-defect vertex and propagated marks down Bruhat covers in descending rank order. No zero-defect vertex acquired a mark.

This exhausts the proposed family: the parabolic restriction never gets a chance to hide a detector. The result supports the assertion for these five tops, not in general.
