REPORT:

**No counterexample exists in the \(k=3,\ (x,y,p;q,h)=(4,7,0;3,10)\) class.** All 70 heavy trees fail before any forward arc is placed. Every tree has a subdivider arc that cannot have a private cut, even if \(D[Y]\) is chosen solely to make that one arc critical.

The exact test used the path \(01,12,23\) and star \(01,02,03\) on \(X\), each with all 35 multisets of four leaf heads. Write \(H_i\) for the heavy heads of \(i\in Y\) and \(r_i=4-|H_i|\) for its required internal outdegree. For each heavy arc \(u\to v\), enumerate the 64 sets \(W\subseteq Y\) containing \(u\). Put
\[
B=(H_u\setminus\{v\})\cup\bigcup_{i\in W\setminus\{u\}}H_i.
\]
Discard \(W\) if \(v\in B\). The minimum separator size allowed by the row sums alone is exactly
\[
\min_W\left[|B|+\max\left(0,1+\max_{i\in W}r_i-|W|\right)\right].
\]
Indeed, all heads in \(B\) must be deleted, and each row in \(W\) can use only \(|W|-1\) internal heads before it needs deleted \(Y\)-vertices. With only row sums imposed, that bound is attainable. By the pure-\(Y\)-shore reduction, a minimum above two rules out criticality in every strong completion.

The numbers of trees with exactly \(1,2,3,4,5,6,7\) individually blocked arcs were respectively **17, 8, 3, 18, 18, 5, 1**. For example, on the path with leaf heads \(0,0,1,1\), the arcs from the \(12\)-subdivider to \(1\) and from the \(23\)-subdivider to \(2\) each require three deletions.

The paired leaves explain why the proposed starting point nearly works: in **all 12** two-pair cases the four leaf arcs can have witnesses simultaneously, but this forces the four leaves to induce a bidirected \(K_4\). Deleting their two heavy heads then leaves those four vertices with no outgoing arc to the rest. The hypothesis is therefore ruled out for this class; the general \(k\ge3\) question is not settled.
