REPORT:

**No counterexample exists in the specified switched order-21 family.** Across all \(6^6=46{,}656\) port choices, the sharp minimum was **15 removable heavy arcs** at every trade count. Each additional trade removed one heavy arc but also lowered the maximum number simultaneously critical by one.

| Disjoint trades | Interface matching number | Remaining heavy arcs | Maximum simultaneously critical |
|---:|---:|---:|---:|
| 3 | 6 | 18 | 3 |
| 4 | 5 | 17 | 2 |
| 5 | 4 | 16 | 1 |
| 6 | 3 | 15 | 0 |

For the upper bounds, I enumerated all 14,988 partitions \((L,S,R)\) with \(|S|=2\), both sides nonempty, and no fixed arc from \(L\) to \(R\). These reduced to 5,265 inclusion-minimal sets of possible crossing arcs. Strong connectivity requires hitting every set; a heavy arc is critical exactly when it is the **sole hit** on some set. Only 90 sets admitted a sole heavy hit under the port and trade constraints. Joint SAT tests ruled out scores of 4, 3, 2, and 1, respectively. Each tabulated maximum was attained by a heavy forest and independently verified by reachability on all **232** vertex deletions of size at most two, followed by a separator search for every heavy arc.

A three-trade maximizer has successor masks below, with bit \(j\) denoting an arc to vertex \(j\):
```text
[67594,532553,56,1049091,97,22,52,263488,74912,6160,1048964,
 12292,2624,6656,168192,1204352,917504,50688,1589248,360448,851968]
```
Its only critical heavy arcs are \(0\to16,\ 1\to19,\ 3\to20\), with respective separators \(\{1,3\},\{0,3\},\{0,1\}\) after arc deletion. By contrast, deleting \(0\to11\) leaves three internally vertex-disjoint bypasses: \(0\to1\to13\to11\), \(0\to3\to9\to11\), and \(0\to16\to18\to14\to12\to11\). Thus no two-vertex deletion can make that arc necessary.

This rules out the proposed switching strategy, not a counterexample elsewhere for \(k\ge3\).
