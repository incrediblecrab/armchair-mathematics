REPORT:

No counterexample. At both parameter choices, the largest family retained after an exact minimum cover had size **exactly \(M\)**. Every non-nested pair of intersection blocks fell strictly below \(M\), even allowing deletion of individual sets rather than whole count types.

Let \((a,e,c)\) denote the two intersection-block sizes in pivot slices 0 and 1 and their overlap size. The complete results in cardinalities were:

| \((n,p,q)\) | Product benchmark \(M\) | Optimal product split | Triples screened by pool size | Remaining triples (min-cuts up to symmetry) | All triples attaining \(M\) |
|---|---:|---|---:|---:|---|
| \((34,3,3)\) | \(41{,}226^2=1{,}699{,}583{,}076\) | \(17+17\) | 195 | 1,495 (812) | \((15,16,15),(17,16,16),(17,18,17)\) |
| \((39,3,6)\) | \(2{,}380\cdot10{,}970{,}272=26{,}109{,}247{,}360\) | \(13+26\) | 965 | 1,388 (1,388) | \((11,12,11),(13,12,12),(13,14,13)\) |

The benchmark was computed independently over every product split. For an exact cut example in each case: at \((17,16,16)\), the two pools totaled \(2{,}171{,}208{,}516\) and the minimum cover weighed \(471{,}625{,}440\); at \((13,12,12)\), the pools totaled \(34{,}343{,}299{,}472\) and the minimum cover weighed \(8{,}234{,}052{,}112\). Subtraction gives the respective benchmarks exactly.

The type cuts also bound individual-set choices: averaging any set-level cover over permutations within the four Venn cells gives a fractional type cover of the same weight, and bipartite cover integrality yields a whole-type cover of no greater weight. Thus the pivot-switch hypothesis is ruled out **for these two parameter choices**; the general conjecture is not settled by this computation.
