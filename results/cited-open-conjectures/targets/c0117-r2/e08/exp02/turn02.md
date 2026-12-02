REPORT:

**No counterexample: \(A>B\) for all 1,894 triples.** At each tested total length, the minimum \(A/B\) was **higher** inside the majority-mixed class than outside it. The proposed mixed-curvature mechanism looks unpromising on this grid.

The table gives the exact minimizers \((m,n,d)\) and the integer \(\lfloor 10^9 A/B\rfloor\) at each. Minima were selected by exact rational comparison before truncation.

| \(T\) | Majority-mixed count | Majority minimizer; scaled floor | Outside count | Outside minimizer; scaled floor |
|---:|---:|---|---:|---|
| 288 | 195 | \((135,153,146)\); 1,092,763,222 | 366 | \((135,153,160)\); 1,086,073,142 |
| 320 | 211 | \((151,169,162)\); 1,083,036,606 | 419 | \((151,169,177)\); 1,077,311,363 |
| 352 | 241 | \((166,186,180)\); 1,082,715,083 | 462 | \((166,186,194)\); 1,077,836,083 |

I computed \(p(s,k)\) through \(s=205\) by differencing adjacent bounded-width counts from Gessel’s determinant via the Toda recurrence. For each triple, \(A\) and \(B\) used **all** degree-\(d\) splits; only the mixed mass \(M\) was restricted to \(L_m(i)<0<L_n(d-i)\). Exactly 647 triples satisfied \(2M\ge B\). The strongest concentration occurred at \((119,169,144)\), with \(\lfloor10^9M/B\rfloor=893{,}275{,}905\): even there, over 89% mixed mass did not reverse the full coefficient inequality. This is finite evidence for Conjecture 1.3, not a proof.
