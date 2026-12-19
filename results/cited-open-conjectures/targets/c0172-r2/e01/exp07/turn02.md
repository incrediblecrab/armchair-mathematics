REPORT:

**No counterexample exists in this corridor family.** The exact recursion closed on 11 pairs of traversed and untouched tables. Every pair admits a coloring with root corner colors \((0,1,2)\) after the three intact root edges are added. This covers every finite word in \(S,L\), hence every \((S^pL^q)^r\), without a depth bound.

The corridor uses ports \(AB,AC\) in a triangle with center \(X\): \(S\) crosses \(AX\), while \(L\) crosses \(BX\) then \(CX\). The route recurses between the entry and exit sides of each visited child; unvisited children retain their full stacks. Only crossed edges are deleted, and the merged face is taken as outer.

Here is the complete transition certificate. A representative names a **pair of tables**, and transitions prepend a letter. The last column counts accepted maximal mask signatures for the fixed corner colors \((0,1,2)\), not colorings.

| Representative | Prepend \(S\) | Prepend \(L\) | Accepted signatures |
|---|---|---|---:|
| empty | S | L | 1 |
| S | SS | LS | 1 |
| L | SL | LL | 2 |
| SS | SS | LSS | 1 |
| LS | LSS | LSS | 1 |
| SL | LSS | LSS | 5 |
| LL | SLL | LLL | 8 |
| LSS | LSS | LSS | 1 |
| SLL | LSS | LSS | 5 |
| LLL | LSS | LLLL | 25 |
| LLLL | LSS | LLLL | 1 |

Equality was checked on the capped neighbor counts and all five corner-color rows, not on table sizes. Mask pruning preserves feasibility: for fixed corner colors, an attainable signature can replace another if it contains every corresponding mask, since future joins only add neighbor colors. Direct enumeration independently matched the complete reduced tables for every word through depth two.

For positive \(p,q\), **two copies of \(S^pL^q\) always reach the absorbing state LSS**. Further repetitions therefore cannot yield an obstruction. The hypothesis is dead as a counterexample mechanism; the computation does not decide the conjecture for other near-triangulations.
