REPORT:

**No counterexample exists at \((k,n)=(3,8)\) or \((4,10)\).** Using the stated Mader bounds, the matching-and-tree reduction covers every digraph of these orders that could be a counterexample. The counts below are labeled counts with the \(X\to Y\) matching fixed.

| \((k,n)\) | Omission pairs | Compatible digraphs | Strongly \(k\)-connected | Minimally strongly \(k\)-connected |
|---|---:|---:|---:|---:|
| \((3,8)\) | 729 | 12,544 | 12,543 | 0 |
| \((4,10)\) | 65,536 | 11,082,241 | 11,068,176 | 0 |

**Minimality, not connectivity, was the obstruction.** For every \(|S|<k\), the computation tested directed cuts \((A,C)\) of \(D-S\). An empty cut detects failure of strong connectivity. Once \(D\) passes, a heavy arc \(e\) is critical exactly when it is the sole arc from \(A\) to \(C\) in some tested cut.

At \(k=3\), **12,228** strong candidates had no critical heavy arc and **315** had one; minimality requires all **7**. At \(k=4\), **10,000,992** had none, **734,400** had one, and **332,784** had two; minimality requires all **9**.

The first-order search is exhausted. A counterexample for \(k=3\) would need at least **9 vertices**, and one for \(k=4\) at least **11**. These results do not settle the higher-\(k\) analogue at larger orders.
