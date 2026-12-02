REPORT:

No counterexample in the prescribed family. All **8,220** distinct nonconstant sources had an exact successor at displayed Hamming distance one and minimum rotational distance one. This includes 8,217 steps inside \(D_n\) and three steps to \(1^n\).

| \(n\) | Distinct sources | Internal sources with finite \(G=H\) | Forward flip positions that switched rotation | \(G<H\) |
|---:|---:|---:|---:|---:|
| 47 | 2,056 | 2,055 | 8,360 | 0 |
| 53 | 2,638 | 2,637 | 11,447 | 0 |
| 61 | 3,526 | 3,525 | 16,395 | 0 |

Every nonterminal source had a forward flip that switched rotation, but none yielded a rank earlier than the best displayed flip. At each terminal source, \(G=H=\infty\) with constants excluded. Independently of the neighbor test, I computed each actual successor by minimizing rank over length-\(n\) closed walks avoiding the forbidden prefixes for threshold \(a+1\). This matters because \(G=H\) alone does not establish consecutiveness.

The largest **internal** gap illustrates the result: at \(n=61,\ k=41\), flip the second bit from the left of the specified mechanical word and take its minimum-rank rotation. Its rank is \(494109216260077274\); its exact successor has rank \(658812288346769701\). Their rank XOR is \(2^{60}-1\), so their displayed Gray words differ by exactly the bit \(2^{59}\).

The rotation-switch hypothesis is **ruled out for these three complete source families**. The result supports displayed adjacency there, not a proof for other necklaces or lengths.
