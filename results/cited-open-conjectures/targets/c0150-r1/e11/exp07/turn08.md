REPORT:

**No counterexample found.** Short integer relations among specialized tree functions do exist at every limb order \(s=12,\ldots,15\). But the shortest relations found at each order failed after subdivision, **for every choice of deleted leaves**. The hypothesis works at its intended complement size \(s\); the difficulty is preserving that cancellation at larger complement sizes.

Write \(N_H=D_s\operatorname{ps}(X_H)\), where \(D_s=\prod_{j=1}^s(1-q^j)\). Every relation counted below was checked over the integers: \(\sum d_H=0\), \(\sum d_HN_H=0\), and \(\sum d_HX_H\ne0\). The minimum mass is the smallest **found**, not a proven optimum.

| \(s\) | Trees | Relations found | Minimum mass \(m\) | Relations still cancelling at size \(s+1\) |
|---:|---:|---:|---:|---:|
| 12 | 551 | 787 | 20 | 0 |
| 13 | 1,301 | 2,362 | 22 | 249 |
| 14 | 3,159 | 5,751 | 40 | 2,542 |
| 15 | 7,741 | 12,767 | 42 | 9,432 |

The mass-two search **was exhaustive**: all 43,535 equalities between distinct unordered pair sums of numerators were already equalities before specialization. None supplied the required relation.

**Why 9,444 relations fail regardless of leaf choice.** Subdivision adds \(t^s\operatorname{ps}(X_H)\) to the limb complement polynomial. Its short version has constant coefficient \(1\) and linear coefficient \((L(H)-1)/(1-q)\), where \(L(H)\) counts leaves of \(H\). Thus, after cancellation at size \(s\), the next difference is
\[
-\frac{O(q)}{(1-q)D_s(q)},\qquad O(q)=\sum_H d_H(L(H)-1)N_H(q).
\]
For \(n=1+(2s-1)m\) and \(r=n-s-1\), an \(r\)-vertex component must contain the hub. Edge inclusion–exclusion at a primitive \(r\)-th root therefore forces \(\Phi_r\mid O\) if the full specializations agree. In every row, \(\varphi(r)>\binom{s}{2}\ge\deg O\): with at most four distinct prime factors \(r/\varphi(r)\le210/48\), and with five or more \(\varphi(r)\ge480\). Hence every nonzero \(O\) certifies inequality.

**One reproducible failed lift.** Use zero-based indices in `networkx.nonisomorphic_trees(12)`, with repeated indices denoting multiplicity:
```text
+ 16 44 52 74 95 151 169 214 216 236 255 290 329 329 393 412 417 475 495 545
- 19 32 88 149 155 164 167 211 253 294 296 296 308 333 416 418 448 464 468 518
```
Here \(\sum d_HN_H=0\), but \([p_{(4,3,1^5)}]\sum d_HX_H=1\). The lift has 461 vertices. Its obstruction has \([q^4]O=4\) and degree 65, whereas \(\varphi(448)=192\). Independently, choosing the lexicographically least rooted remainder for each limb (recursively sorted child tuples), the two **full** numerators at \(q=3\) are respectively \(640728229\) and \(265068632\) modulo \(998244353\).

Three relations that passed the \(s+1\) test also failed for every leaf choice. At \(s=15\), masses 42 and 44 failed at complement size 17: modulo \(1000003\), none of the 256 and 65,536 respective free count assignments satisfied the pivot bounds. At \(s=13\), mass 209, the leaf-choice equations through complement size 20 had coefficient rank 282 and augmented rank 283 modulo the same prime. Direct full-numerator comparisons also separated all 4,071 sampled lifts across six relations.

That rules out all leaf choices for **9,447 of the 21,667 relations found**, not all possible relations. The evidence points against this subdivision construction as a route to a counterexample; it does not settle Conjecture 2.11.
