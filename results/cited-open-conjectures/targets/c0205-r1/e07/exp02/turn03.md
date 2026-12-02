REPORT:

**The ordered two-gap family is excluded.** At \(k=4,n=15\), all three first-crossing choices gave checked SAT refutations with the second crossing left free among \(13\to8,\ 12\to8,\ 12\to7\).

| First crossing | Before connectivity cuts | After 2,278 prefix-cut clauses | Verified RUP additions, including the empty clause |
|---|---|---|---:|
| \(3\to8\) | SAT | UNSAT | 3,759 |
| \(4\to8\) | SAT | UNSAT | 3,474 |
| \(4\to9\) | SAT | UNSAT | 5,139 |

The degree pruning did not fix the classes in advance. With \(x,y\) the counts of outdegree-four and indegree-four vertices, \(z=15-x-y\), \(t\) the number of arcs from the first class to the second, and \(h\) the heavy-arc count, exact counting left eight profiles. All had \(z=0\), \(12\le h\le13\), and \(4\le t\le5\). The key bound was \(10h\le9(15+z)\): each heavy arc’s unique-crossing witness charges \((|L|-1)+(|R|-1)=10\) nonneighbors across its two endpoint copies. Fragment disjointness makes those charges distinct at each copy, which has at most nine nonneighbors.

Connectivity was decisive: after each deletion of at most three vertices, every nontrivial prefix of the surviving order must have an arc crossing in each direction. These necessary conditions alone contradicted every branch after pruning; **no assumption that other heavy-arc witnesses are interval cuts was needed**. No completion reached the full 576-deletion check, so there is no extra-witness count or candidate adjacency. This rules out the specified construction, not unrestricted order 15 or the general \(k\ge3\) case.
