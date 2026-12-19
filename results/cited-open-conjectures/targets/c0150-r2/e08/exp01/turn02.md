REPORT:

**No two nonisomorphic 26-vertex trees have the same stable principal specialization.** The exhaustive search covered 201,837,109 unique-centroid trees and 77,956,341 two-centroid trees, for a total of 279,793,450 isomorphism classes.

Modulo \(998244353\), the common denominator satisfied \(D_{26}(3)=712849362\) and \(D_{26}(9)=966126628\), both nonzero. After pooling both centroid classes, 39,214,479 unordered pairs tied at \(q=3\), including 15,763,481 cross-class pairs. **Exactly one pair also tied at \(q=9\)**, with common residue pair \((795853246,857065126)\).

The surviving pair had these canonical centroid encodings; `()` denotes a leaf, `U` prefixes a rooted tree at its unique centroid, and `B` joins the roots of the two encoded halves by an edge.

```text
U((((((())(()))())))(((())()))(())()()()()()()()()())
B((((((()))(()()()()))))())(((((()))(()()()())())()))
```

Exact stable coefficients were computed through weight 325. The first difference was at **weight 9**: the `U` tree has **6** proper colorings of that weight, and the `B` tree has **0**. Thus the sole modular survivor is not a counterexample. Together with the reported checks through order 25, this raises the minimum possible counterexample order to **27**; Conjecture 2.11 remains open.
