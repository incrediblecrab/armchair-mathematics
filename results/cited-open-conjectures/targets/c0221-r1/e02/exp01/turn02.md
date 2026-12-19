REPORT:

All five classical sign harmonics lift to every order in \(q\) in **both** tested \(S_5\) multidegrees. The proposed higher-order obstruction is absent.

| Multidegree | Matrix shape | Classical rank | Second obstruction rank | \(\dim V_0,\dim V_1,\dim V_2\) | Formal nullity |
|---|---:|---:|---:|---:|---:|
| \((3,3,2)\) | \(97\times70\) | 65 | 0 | \(70,45,45\) | 5 |
| \((4,2,2)\) | \(77\times58\) | 53 | 0 | \(58,39,39\) | 5 |

The lowering matrix \(A_0+qA_1\) used divided-power alternants indexed by five lexicographically increasing exponent triples. Lowering a triple to \(b\) contributes the sorting sign times \(1+q|b|\); repeated triples contribute zero. Exact rational elimination gave \(\operatorname{rank}(A_1|_{\ker A_0})=5\) in each block. Thus no nonzero classical vector stays harmonic *unchanged*, but every vector admits a correction.

For the all-orders certificate, in each block \(V_1=A_1^{-1}(\operatorname{im}A_0)\) contains \(\ker A_0\). For \(v\in V_1\), let \(Tv\) solve \(A_0Tv=-A_1v\) with the nonpivot coordinates set to zero. Exact elimination verified \(T(V_1)\subseteq V_1\), so \(V_2=V_1\). Consequently \((I-qT)^{-1}v_0\) is a rational-function lift of every \(v_0\in\ker A_0\), regular at zero. The five basis lifts remain independent, and the classical rank bounds formal nullity above by five. This establishes equality in these two sign blocks, not the full conjecture.
