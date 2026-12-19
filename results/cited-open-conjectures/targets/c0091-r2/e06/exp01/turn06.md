REPORT:

**No counterexample exists at order 20 or 22.** Both nonisomorphic censuses reached their expected totals. Combined with the census through order 18, any counterexample to Question 4.1 must have at least **24 vertices**.

| Order | Connected simple cubic graphs | Checked ≤4-colour witness | Verified `FFqbG` subgraph | No colouring at any palette, without `FFqbG` |
|---:|---:|---:|---:|---:|
| 20 | 510,489 | 509,650 | 839 | 0 |
| 22 | 7,319,447 | 7,311,833 | 7,613 | 1 |

Every witness passed both checks: unequal colours on every edge and exactly two colours in every open neighbourhood. For `FFqbG`, none of its 83 proper vertex partitions satisfies the neighbourhood rule at all its degree-three vertices, so even a non-induced embedding rules out every palette.

The sole `FFqbG`-free rejection has graph6 `UF???[?PK@@C?A?@????Fg?@_?GS??K?C?A_??WG`. It has a short certificate: start with a three-leaf star. For each pair of leaves, take a fresh `FFqbG`, split its unique degree-two vertex into two degree-one endpoints, and attach the copy by identifying those endpoints with the chosen leaves. The endpoints must receive different colours: equal colours would descend to a proper partition of `FFqbG` satisfying the rule at every degree-three vertex. Thus the star centre sees **three pairwise distinct colours**, contradicting the definition. An independent unrestricted equality-SAT check also rejected this graph, with a verified 19-addition RUP proof.

The order-20/22 hypothesis is excluded. The evidence favours an affirmative answer to Question 4.1, but does not prove it in general.
