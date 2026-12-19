REPORT:

Neither target is a counterexample. In the action of \(\mathrm{PSU}_n(q)\) on the nonsingular lines of \(\mathbb F_{q^2}^n\) for the Hermitian form \(H(v,v)=\sum_i v_i^{q+1}\), both exact proportions exceed \(89/325\).

| \((n,q)\) | Action degree | Derangements / group order | Reduced \(\delta\) | \(\delta-89/325\) |
|---|---:|---:|---:|---:|
| \((4,7)\) | 102900 | \(479675353024/1165572172800\) | \(24900091/60505200\) | \(108302671/786567600\) |
| \((9,2)\) | 43776 | \(143707530414786464977920/325473292721108444774400\) | \(6794450988656011/15388284309995520\) | \(167727853544720459/1000238480149708800\) |

I evaluated the determinant-filtered partition sum and checked it by a second exact sum that tracks determinant exponents modulo \(q+1\) directly. Both counts include mixed elements: a norm-one eigenvalue gives a fixed nonsingular line exactly when its partition contains a size-one Jordan block. Quotienting by the scalar center does not change the proportion. The computation reproduced all three supplied check fractions.

The determinant-one restriction **increased** the proportion in both targets. The closer case, \((4,7)\), still exceeds the threshold by more than \(0.13\). This rules out both proposed actions, not the entire unitary family or a counterexample elsewhere.
