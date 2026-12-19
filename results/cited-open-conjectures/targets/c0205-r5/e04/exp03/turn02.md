REPORT:

The planted-bag hypothesis is excluded for both tested endpoint classes. Whether all four middle endpoints lie on the forward matching or at least one lies off it, the exact maximum is **2 additional private heavy arcs out of 12**. In each class, SAT was UNSAT when at most 9 heavy arcs were allowed to lack a private cut, and a completion with exactly 10 lacking one passed all 172 vertex-deletion checks. Thus at most **53 of 63 arcs** are critical: 47 by degree, four planted, and two additional.

An attaining example for the all-matched class has \(X=\{0,\ldots,8\}\), \(Y=\{9,\ldots,17\}\), and \((s,t)=(8,17)\). Its outgoing row masks in vertex order, with bit \(j\) denoting head \(j\), are:
```text
770, 1281, 2072, 4116, 268, 16576, 32928, 65632, 98,
1031, 131587, 12297, 10288, 6164, 229632, 81992, 180352, 9856
```
Deleting \(\{8,17\}\) witnesses the four planted arcs \(9\to2,\ 11\to0,\ 12\to5,\ 15\to3\) at their respective bag boundaries. Write \(R=\{5,6,7,14,15,16\}\) for the right bag. The two additional private cuts are \(P=R,\ S=\{3,17\}\) for \(14\to8\), and \(P=V\setminus R,\ S=\{5,6\}\) for \(17\to7\); in each case the indicated arc is the sole crossing from \(P\) to \(V\setminus(P\cup S)\).

The example is **not minimal**. For instance, after deleting \(9\to0\), three replacement paths have disjoint interiors: \(9\to1\to0\), \(9\to10\to0\), and \(9\to2\to11\to0\). No two vertex deletions can block all three. The tested construction therefore supplies no counterexample to the proposed \(k=3\) analogue; it does not decide the unrestricted question.
