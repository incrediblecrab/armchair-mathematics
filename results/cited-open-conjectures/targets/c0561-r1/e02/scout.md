**I don’t know a pre-paper counterexample. The \(335\)-member seed at \((11,4)\) can be ruled out exactly: every subfamily with at least \(331\) members still shatters a five-set.** This rules out one host, not the other triple systems or the conjecture.

1. **Forbidden triples: upper shadows and inclusion–exclusion.** For the proposed seed \(H=\{123,345,156\}\), take \(S=\{7,8,9,10,11\}\). For a fixed \(T\subseteq S\) of size \(j=0,\ldots,5\), its trace multiplicity is respectively
   \[
   (9,3,6,17,15,6).
   \]
   Thus with at most four deletions, the only way to stop shattering \(S\) is to empty a singleton class \(\{t\}\). Its three members are exactly \(E\cup\{t\}\) for \(E\in H\). Delete those three and put \(R=(S\setminus\{t\})\cup\{2\}\). The remaining trace multiplicities on \(R\), **per individual trace** \(T\), are:

   | | \(\lvert T\setminus\{2\}\rvert=0\) | 1 | 2 | 3 | 4 |
   |---|---:|---:|---:|---:|---:|
   | \(2\notin T\) | 4 | 3 | 9 | 18 | 15 |
   | \(2\in T\) | 5 | 6 | 14 | 14 | 6 |

   These count extensions of \(T\) outside \(R\) to a four-set containing an edge or a six-set avoiding all edges, excluding the three deletions. For example, a singleton in \(R\setminus\{2\}\) extends by either \(345\) or \(156\) at rank four, and by \(R^c\setminus\{5\}\) at rank six. Every entry exceeds one, so the last deletion cannot stop \(R\) from being shattered.

2. **Icosahedron: the Kramer–Mesner orbit-incidence method** for designs is a close precedent. Use a row for the ordered pair \((T,S\setminus T)\): an orbit hits the row if some member contains the first part and avoids the second. For fixed \(S\), missing-trace choices need only range over orbits of its stabilizer; the missing trace need not itself be fixed. Burnside’s lemma gives a check more specific than the total subset-orbit count: there are **24 six-set orbits under rotations and 18 under full symmetry**. The LYM inequality forces any \(793\)-member antichain to use rank six, since every other level has size at most \(792\). The uniform Frankl–Pach bound rules out using rank six alone.

3. **Seven coordinates: cross-intersecting triples and Kruskal–Katona.** Write the restriction as triples \(C\) together with complements of triples \(D\). It is Sperner exactly when every member of \(C\) meets every member of \(D\). A trace \(T\) on \(S\) is missing exactly when \(C\) misses \(T\) and \(D\) misses \(S\setminus T\). This gives a direct encoding in the bipartite double cover of the Kneser graph \(KG(7,3)\). The triples forbidden to \(D\) form the lower shadow of \(\{[7]\setminus A:A\in C\}\), so Kruskal–Katona bounds \(|D|\) from \(|C|\). That is a size bound, **not** a reason to assume colex order: it does not certify the trace profile. The classical symmetric-chain decomposition also explains the deficit coefficients: the proportion of rank-\(j\) sets starting a chain is \((\binom7j-\binom7{j-1})/\binom7j\), giving exactly \(105,90,70,42\) after scaling.
