REPORT:
Neither \(n=33\) pin yields a counterexample. Both pools initially exceed the star size \(2^{28}=268,435,456\), but every branch falls below it once a second three-witness signature is either fixed or excluded. No min-cut search was needed.

| \(B\) | Pinned signature \(R\) | Initial pool, \(\lvert W\rvert\ge3\) | Only triple is \(R\) | Largest pool with a second triple \(Q\) |
|---|---|---:|---:|---:|
| \(\{0,1,4,9,11\}\) | \(\{0,11,22\}\) | 302,606,381 | 161,945,648 | 225,956,430 |
| \(\{0,1,5,10,12\}\) | \(\{0,5,10\}\) | 291,094,411 | 157,919,701 | 231,669,836 |

These are exact counts of candidate sets, hence **upper bounds**, not claimed family sizes. For each pin, the computation verified \(W(\bigcup_{t\in R}(B+t))=R\). If \(R\) is the only selected triple, the count retains exactly the sets with \(W=R\) or with \(|W|\ge4\) and \(W\cap R\ne\varnothing\). Otherwise every member must have at least three witnesses and meet both \(R\) and the selected \(Q\). All 1,395 realizable second triples were checked for each pin. The largest pools occurred at \(Q=\{11,22,32\}\) and \(Q=\{0,3,10\}\), respectively.

Thus both minimum-triple pins are ruled out for strict gain. This supports the conjecture in these two cases; it does not rule out families with other pins for either \(B\).
