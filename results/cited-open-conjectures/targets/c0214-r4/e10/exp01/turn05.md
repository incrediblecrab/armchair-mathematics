REPORT:

No counterexample. The tip density is strictly positive on \(0<x<1\) for **every connected, top-right-tip-retaining core of outer width 13 or 14**. The corner-deletion recurrence reproduced both logged density polynomials. In every case below, writing \(d=\deg H_C\), the exact expansion \(H_C(x)=\sum_i B_i x^i(1-x)^{d-i}\) had nonnegative integer coefficients, at least one positive. Thus every northeast-ribbon beta moment is positive, not just the sampled evaluations.

| Outer width | Connected cores certified | Largest \(d\) | Minimum \(H_C(1/2)\) | Minimum slope \(\int_0^1 H_C(x)\,dx\) |
|---:|---:|---:|---:|---:|
| 13 | 5,692,636 | 24 | \(1/4096\) | \(1024/16900975\) |
| 14 | 21,785,872 | 26 | \(1/8192\) | \(1024/35102025\) |

The full staircase uniquely attained each minimum slope, with density \(2^{w-1}x^{w-1}(1-x)^{w-1}\). Stripping common leading rows handles intervals not retaining the tip; disconnected shapes have zero slope. Since \([t^r]Z^t=(\log Z)^r/r!\), these results and the earlier exhaustion rule out a negative coefficient on **all 77,542,376 proper intervals of outer width at most 14**.

The cancellation targeted by the hypothesis was substantial. For \((14,13,11,9,7,5,3,1)/(12,10,8,6,4,2)\), all 254 nonempty corner-subset terms contributed at \(x=1/2\). On **each** side, the odd subsets summed to \(64/8192\) and the even subsets to \(63/8192\), leaving \(1/8192>0\).

Beyond the exhaustion, the width-19 core \((19,17,15,13,11,9,7,5,3,1)/(16,14,12,10,8,6,4,2)\) had nine eligible corners on each side. Its exact density was \(2x^{10}(1-x)^9\), giving slope \(2\cdot10!\,9!/20!=1/923780\). The evidence favors tip-density nonnegativity even with many simultaneous deletions; arbitrary width remains open.
