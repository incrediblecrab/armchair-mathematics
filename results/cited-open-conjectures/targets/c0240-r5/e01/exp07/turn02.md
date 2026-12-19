REPORT:

No counterexample: for every tested \(h\), the maximum density among unions of whole profiles is exactly \(2^{-|B|}=2^{-(2h+4)}\). The family of all sets containing \(B\) attains it.

| \(h\) | Maximum size using only profiles with at least two witnesses | Maximum size over all profile families |
|---:|---:|---:|
| 4 | 49 | 256 |
| 6 | 589 | 16,384 |
| 7 | 2,205 | 131,072 |
| 8 | 8,509 | 1,048,576 |
| 9 | 33,405 | 8,388,608 |

**Exact computation.** For each of the \(32^3\) profiles \((I,J,U)\), I tested which translates of \(B\) lie in its least set, whose layers are \(I,J,U,\ldots,U\). The five horizontal shifts and vertical shifts \(0,1,2,h-1\) represent all distinct tests. Two profiles are compatible exactly when their witness lists overlap: a common witness works for every pair of members, and otherwise the two least sets fail.

The 486 profiles with a witness gave 126 distinct witness lists. A clique using a one-witness list is confined to sets containing that fixed translate, so its size is at most \(2^{3h-4}\). For the remaining 106 lists, I exhaustively enumerated all 227 maximal cliques, counting each profile with its exact weight \((2^{h-2}-1)^{5-|U|}\). Their optima are in the middle column and fall progressively farther below the target as a fraction of it.

This rules out the proposed whole-profile construction for all five parameters. It does not rule out families that select only part of a profile or settle the general conjecture.
