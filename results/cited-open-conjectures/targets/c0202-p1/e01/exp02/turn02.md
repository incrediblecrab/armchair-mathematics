REPORT:
No counterexample was found. All **62,556** cuts with a first occurrence in both halves gave consecutive first-occurrence words at Hamming distance **one without rotation**. The proposed rotation-switch mechanism is ruled out for the specified seeds and \(4\le s\le10\), not for other cuts.

| \(n\) | Seeds | Distinct cuts | Cuts with hits on both sides | Displayed distance \(>1\) |
|---:|---:|---:|---:|---:|
| 41 | 3,790 | 19,357 | 16,921 | 0 |
| 43 | 4,329 | 22,574 | 19,708 | 0 |
| 47 | 5,515 | 29,757 | 25,927 | 0 |

The outward scans rejected each intervening rank by finding a smaller-rank rotation. Every retained pair satisfied \(u+v=2C-1\), hence \(g(u)\oplus g(v)=2^s\). The maximum number of skipped ranks was identical at all three lengths: **2, 2, 10, 18, 34, 58, 138** for \(s=4,\ldots,10\), respectively.

For an independently checked example attaining 138, take \(n=41\), \((a,b,c,d,e)=(3,1,1,2,31)\), and \(s=10\). The cut is \(C=251971415040\); the consecutive first-occurrence ranks are \(u=C-70\) and \(v=C+69\). Literal rotations and prefix-parity ranks confirmed both endpoints and excluded all 138 interior ranks. The displayed words differ by exactly \(2^{10}\) under XOR.
