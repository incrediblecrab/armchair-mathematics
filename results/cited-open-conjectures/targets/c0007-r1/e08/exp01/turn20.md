REPORT:

**No counterexample was certified.** The 88-blue-edge budget is excluded, and minimum blue degree seven is excluded at all three budgets. Any 25-vertex avoider must therefore have **89 or 90 blue edges and minimum blue degree six**.

| Blue edges | Minimum blue degree 7 | Minimum blue degree 6 |
|---:|---|---|
| 90 | Excluded | Unresolved; \(e_B(A)\in\{58,59,60,61\}\) |
| 89 | Excluded | Unresolved; \(e_B(A)\in\{58,59,60\}\) |
| 88 | Excluded | Excluded |

Here \(A\) is the set of 18 red neighbours of a degree-six vertex. At budget 88, the credit bounds forced a red-triangle-free 12-set \(T\subset A\). Exact enumeration gave 301 ordered colourings of \(T\), in five isomorphism types. For \(e_B(A)=59\), all five types gave RUP-checked contradictions. For \(e_B(A)=58\), four types had empty local catalogues and the fifth gave a RUP-checked contradiction. No timeout was counted as an exclusion.

The mark/block detector agreed with the direct ordered-path test on all 32,768 six-vertex colourings, rejecting exactly 1,024. As a lower-bound control, the red join of two consecutive copies of the 12-vertex red mask `0x55295ebbc1a0570` gave zero red \(K_5\) among 42,504 five-sets and zero blue \(\mathrm{AP}_6\) among 134,596 six-sets. The mask uses lexicographic pairs, least-significant bit first.

The credit method narrowed the search, but **both \(R_{\mathrm{ord}}(K_5,\mathrm{AP}_6)=25\) and the conjectured value 26 remain possible**. A 25-vertex avoider in either unresolved branch would establish 26; excluding both branches would establish 25 and refute the formula.
