REPORT:

**No counterexample at \((k,\ell)=(6,6)\). The exact ordered Ramsey number is \(28=\lceil(6-\tfrac12)(6-1)\rceil\).** The three-anchor search rules out every avoiding colouring on 28 vertices. This confirms one parameter pair, not the general conjecture.

The five edge counts are exhaustive: the minimum blue degree is 7, giving at least 98 blue edges, and the four peels give at most \(27+26+25+24=102\). Thus at least 20 vertices have blue degree exactly 7, enough to choose three mutually red anchors. Their three gap heights sum to at most 2: otherwise path prefixes totalling three vertices splice into the anchor triangle to form a red monotone six-cycle.

| Blue edges | Result | Independently checked RUP additions |
|---:|:---:|---:|
| 102 | UNSAT | 128,696 |
| 101 | UNSAT | 135,377 |
| 100 | UNSAT | 145,233 |
| 99 | UNSAT | 63,713 |
| 98 | UNSAT | 21,674 |

The exact red test forbade two clockwise three-edge red paths on complementary arcs with the same endpoints. The exact blue test used the **left-start** interval DP. Peeling was used only in the valid direction: a survivor forces a blue alternating path, not conversely.

**Matching 27-vertex certificate.** Label vertices \(0,\ldots,26\), with \(L=[0,4]\), \(M=[5,23]\), \(R=[24,26]\). Colour \(L\) and \(R\) internally blue; within \(M\), colour \(ij\) blue exactly when \(|i-j|<5\). The blue edges between blocks are exactly
\[
\{1,3\}\times\{5,6,7\},\quad
\{20,21,22,23\}\times\{25\},\quad
\{23\}\times\{24,26\},\quad
\{0,2,4\}\times\{24,26\}.
\]
All other edges are red. This gives 97 blue edges. Direct enumeration of all \(\binom{27}{6}=296{,}010\) six-subsets counted **0 red \(\mathrm{MC}_6\)** and **0 blue \(\mathrm{AP}_6\)**.
