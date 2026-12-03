REPORT:
Neither `answer_P` nor `answer_notP` was proved. **Lean verified that every vertex of a smallest counterexample has a marked incoming edge, every marked cycle branches, and deleting a proper directed cycle forces an outside vertex to point to both ends of a cycle edge.**

The complete `sorry`-free Lean texts are the **Turn 4** block (`VertexDeletion`) and the **Turn 5** block (`CycleSetDeletion`); both compiled with `[exit 0]`. Under their hypotheses `hr`, `hbad`, and `hmin`, the proof term giving a simple marked cycle is
```lean
VertexDeletion.marked_cycle r hr (VertexDeletion.marked_incoming r hr hbad hmin)
```

**Single deletion.** Write \(d_i(v)=|N_i^+(v)|\). A mark \(v\to x\) means that the edge exists, \(d_1(v)=d_2(v)+1\), and every second neighbor of \(v\) has a witness other than \(x\). Delete \(x\). The remainder is nonempty because \(x\) is bad and therefore has an outneighbor distinct from itself. Minimality gives a vertex \(v\) good in the remainder. Its first neighborhood is exactly its old one minus \(x\); every surviving two-step path was also an old path. Thus
\[
d_1(v)-1\le d'_1(v)\le d'_2(v)\le d_2(v)<d_1(v).
\]
All three middle quantities equal \(d_1(v)-1\). Hence \(v\to x\), and the surviving second neighborhood, being a subset of the original of equal size, equals it. This proves `deletion_rigidity` and `marked_incoming`. Following marked predecessors until the first repetition gives a simple marked cycle; looplessness and asymmetry exclude lengths one and two.

**Branching.** `marked_branches` proves that if \(v\to x\) is marked and \(d_1(v)\le d_1(x)\), then \(v\) marks another vertex. Indeed, \(N_1^+(x)\) cannot fit inside \(N_1^+(v)\setminus\{x\}\). Choose \(w\) in the former but not the latter. Looplessness gives \(w\ne x\), and asymmetry gives \(w\ne v\), so \(w\in N_2^+(v)\) via \(x\). If \(x\) were the only marked target, each other outneighbor \(y\) of \(v\) would be the **unique** intermediate for some second neighbor \(t_y\): otherwise the same tightness equality would mark \(v\to y\). These \(t_y\) are distinct, and none is \(w\), since \(w\) has a witness through \(x\). This would inject \(d_1(v)-1\) vertices into \(d_2(v)-1\) vertices, contrary to tightness. On a cycle the outdegree cannot strictly decrease along every edge, so `cycle_branches` applies. In particular, a **shortest** marked cycle has a marked edge leaving it: an extra marked edge to a nonsuccessor on the cycle would close a shorter marked cycle.

**Simultaneous deletion.** Delete a set \(S\). For \(v\notin S\), put \(A=N_1^+(v)\cap S\), \(B=N_2^+(v)\cap S\), and let \(H\) be the second neighbors outside \(S\) whose every intermediate lies in \(S\). The losses are exactly \(|A|\) first neighbors and \(|B|+|H|\) second neighbors. Thus `deletion_balance` gives the exact criterion
\[
v\text{ is good after deletion}\quad\Longleftrightarrow\quad
|A|-|B|\ \ge\ d_1(v)-d_2(v)+|H|.
\]
If \(S\) is a proper nonempty directed cycle with successor \(\sigma\), minimality supplies such a \(v\). Put \(T=\{a\in A:\sigma(a)\in A\}\). The successor map injects \(A\setminus T\) into \(B\): each image is reached in two steps, is not a first neighbor, and lies in \(S\). Consequently
\[
|T|\ \ge\ |A|-|B|\ \ge\ d_1(v)-d_2(v)+|H|\ >0.
\]
This is `minimal_cycle_cover_attachment`, verified more generally for a set covered by disjoint directed cycles. It applies in particular to a shortest marked cycle, which is proper by branching.

**Where the attack stops.** The outside vertex reaches both ends of a cycle edge, but the proof does not make either attachment edge marked. Nor does individual marking control joint witness loss: with only \(v\to a,v\to b,a\to w,b\to w\), both edges out of \(v\) are marked, yet deleting \(a,b\) together loses \(w\) while \(w\) itself survives. The cycle and attachment conditions narrow the structure of a smallest counterexample; they do not contradict its existence.
