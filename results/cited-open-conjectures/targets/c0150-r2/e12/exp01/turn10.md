REPORT:

**No two nonisomorphic 30-vertex trees have the same stable principal specialization.** The exhaustive search covered all **14,830,871,802** isomorphism classes: 10,975,442,036 with a unique centroid and 3,855,429,766 with two centroids. This rules out the order-30 counterexample hypothesis. Together with the reported searches through order 29, it leaves order 31 as the first unexcluded order; it does not prove Conjecture 2.11 in general.

Modulo \(998244353\), the common denominator \(D_{30}(q)=\prod_{j=1}^{30}(1-q^j)\) had nonzero residues \(D_{30}(3)=861180377\) and \(D_{30}(9)=194505827\). Pooling both centroid classes, **110,170,879,183** unordered pairs tied at \(q=3\); only **116** also tied at \(q=9\). Every one of those 116 pairs separated by an exact stable coefficient, counted using proper colorings of weight \(w\) with colors \(0,\ldots,w\).

| First differing weight \(w\) | 9 | 10 | 11 | 12 | 13 | 14 | 15 |
|---|---:|---:|---:|---:|---:|---:|---:|
| Pairs | 4 | 4 | 21 | 42 | 37 | 7 | 1 |

The last pair to separate had common residue vector \((259593433,847734594)\). Its trees have rooted-half encodings `(969391360, 1046967808)` and `(924782272, 1014554368)`: read each integer in binary from left to right, with `1` opening a vertex and `0` closing it, then join the two roots in each pair by an edge. Both series vanish through weight 14, but their \(q^{15}\) coefficients are **16 and 7**, respectively. This is a certificate of inequality, not a counterexample.
