REPORT:
**There is no counterexample at \(s=5\).** An order-5 plane would require ten pairwise compatible oriented 2-factors of \(K_6\), but the exact maximum is **four**. The numbers of cliques of sizes \(0,1,2,3,4\) were respectively \(1,80,810,1440,270\); none had size five or larger.

To reproduce the bound, enumerate permutations \(p\) of \(0,\ldots,5\) with no 1- or 2-cycles, keeping the lexicographically smaller of \(p,p^{-1}\). This gives 60 Hamilton cycles and 20 oriented triangle pairs. Join \(p,q\) exactly when \(p\) agrees with \(q\) at one vertex and with \(q^{-1}\) at one vertex: these are the shared edges with matching and opposite directions, respectively. Starting from the empty clique, recursively append each common neighbor larger than the last vertex. This visits every clique exactly once. One maximum clique, in cycle notation, is
\[
(012)(345),\quad (013524),\quad (014325),\quad (015423).
\]

The exclusion is unconditional at this order: normalizing any order-5 signed quotient leaves ten columns, each encoding a spanning 2-factor. Every pair of those columns has support overlap two and inner product zero, so it must pass exactly the tested adjacency rule. Thus the search rules out \(s=5\) outright, without assuming symmetry or a particular biplane. It does not settle Payne’s conjecture for other orders.
