I don’t know a published counterexample or have an exact colouring certificate. The strongest reduction I can justify is at **\((3,9)\): testing zero and one exceptional vertex is exhaustive**, provided every linear order is allowed. This is a deduction from the degree bounds in the question, not a result I attribute to the literature.

**\((3,9)\) — the pentagon family.** The classical reference point is the Andrásfai–Erdős–Sós minimum-degree theorem: a triangle-free graph on \(n\) vertices with minimum degree strictly greater than \(2n/5\) is bipartite. The balanced pentagon blow-up attains that threshold. The theorem itself does not classify the proposed witnesses, but the following shortest-odd-cycle argument narrows the search:

1. Let \(d(v)\) be red degree. Using the stated bounds, the red graph has independence number at most eight, all deficits \(8-d(v)\) are nonnegative integers, and their sum is at most four. Delete the three vertices of largest deficit. The remaining 17 vertices have total **original** deficit at most one. They cannot induce a bipartite graph, since one side would have size at least nine.
2. Take a shortest odd cycle \(C\) in those 17 vertices, of length \(g\). It is chordless, and each other remaining vertex sees at most two vertices of \(C\): three or more neighbours would delimit an odd gap giving a shorter odd cycle. Each deleted vertex sees at most \(\lfloor g/2\rfloor\) cycle vertices by triangle-freeness. Counting original degrees on \(C\) gives
   \[
   8g-1\ \le\ \sum_{v\in C}d(v)\ \le\ 34+3\lfloor g/2\rfloor.
   \]
   This rules out \(g\ge7\), so \(C\) is a pentagon.
3. For this pentagon,
   \[
   \sum_{x\notin C}\bigl(2-|N_R(x)\cap C|\bigr)
   =\sum_{v\in C}(8-d(v))\le1.
   \]
   Thus at most one vertex is exceptional, and if present it has **one** pentagon neighbour, not zero. With no exception, every pair of nonconsecutive pentagon types is independent. The five pair sizes sum to 40 and are each at most eight, forcing all five types to have size four. Hence the only zero-exception completion to order is the balanced pentagon blow-up.

**\((7,5)\) — longest-path ranks.** The classical Gallai–Roy path-colouring argument gives a compact encoding. In each clockwise gap, label each common red neighbour by its longest forward red path ending there. Labels strictly increase on forward red edges, so each label class is a blue clique of size at most four. This gives the useful constraint \(|S_i|\le4p_i\) in *every* occupancy case. Only the red calculation uses clockwise order.

**\((4,7)\) — Ramsey products.** The classical Ramsey product construction suggests the proposed nonuniform blow-up. For each feasible placement, record its set \(D\) of repeated quotient ranks. The five **undoubled** ranks must hit every \(D\); only inclusion-minimal sets need be retained. One pruning rule follows directly from the path: both \(1,7,2,6,3\) and \(2,6,3,5,4\) standardize to \(\mathrm{AP}_5\), so a feasible placement must have a repetition *within each* of those two subpaths.

**Independent check for all three searches.** The forbidden-submatrix viewpoint of Füredi and Hajnal gives an exact test for these odd alternating paths. At each cut of the original order, form the blue adjacency matrix with left vertices increasing down the rows and right vertices **decreasing** across the columns. A blue \(\mathrm{AP}_{2t+1}\) exists exactly when some cut has \(t+1\) selected rows and \(t\) selected columns with ones at selected positions \((i,i)\) and \((i+1,i)\) for every \(1\le i\le t\). This checks the paper’s path orientation without assuming rotation or reversal symmetry.
