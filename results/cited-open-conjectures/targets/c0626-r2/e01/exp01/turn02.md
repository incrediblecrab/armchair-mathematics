REPORT:

**The seven-extra-term construction is ruled out for every \(r=8m\), \(m\ge1\).** At \(r=8\), six extras can avoid a 12-term zero sum, but no choice of seven can. The exact search visited `1, 26, 429, 2576, 2053, 560, 156, 0` surviving prefixes at depths 0 through 7.

For each subset \(J\) of extras, let \(w\) be the weight of its binary XOR and \(A\) its cyclic sum. A completion requires one term on each of \(w\) axes and \(b=(12-|J|-w)/2\) whole pairs. It exists exactly when \(b\) is an integer in \([0,8-w]\) and \((-A-b)\bmod 4\le w\). The search rejected a prefix as soon as any subset passed this test. Symmetry pruning loses no witness: the lexicographically greatest encoding under axis and extra permutations has descending extras, and among axes tied on all earlier columns, the next column has its ones first.

For \(r\ge16\), lifting any 15 rows to \((v,1)\in C_2^7\oplus C_8\) gives a nonempty zero sum because the Davenport constant is 15. Its length must be eight, so those eight rows have XOR zero. After deleting them, any target selection in the smaller instance extends: the chosen extras require singles on an even number \(w\) of deleted axes. Use \(w/2\) singles of each label and \((8-w)/2\) whole pairs. This restores eight terms with cyclic sum \(4\equiv0\pmod4\).

Thus every sequence in this family has \(N_{r+4}>0\) at length \(2r+7\). This eliminates the proposed counterexample family; it does not settle the conjecture for unrestricted sequences.
