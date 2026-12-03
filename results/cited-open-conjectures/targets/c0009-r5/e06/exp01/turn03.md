REPORT:

**The width-4 hypothesis is ruled out.** At \((a,b)=(4,9)\), every coloring of \(K_{25}\) whose red edges have circular distance at most 4 contains a red reflective alternating 4-path or a blue monotone 9-cycle. This excludes all \(2^{100}\) colorings in the family without assuming rotational symmetry.

Enumerating all 12,650 four-subsets in both path orientations gave 380 nontrivial red-path clauses. All 2,042,975 nine-subsets gave 1,883,225 distinct blue-cycle clauses, including 350 of minimum length five. The 380 path clauses and just 44,916 cycle clauses already yielded **UNSAT** in both Glucose and MiniSat.

An independent encoding tracked increasing blue paths on eight vertices and forbade extending one to a ninth vertex with blue edges to both endpoints. Its 1,171 variables and 7,316 clauses yielded a refutation independently checked by unit propagation through the empty clause: 2,858 additions, SHA-256 `c2a87b56b197e782b3be758e9ce4bbc71694e36817098b8e6fc4d859fc51e347`.

Thus any counterexample at \((4,9)\) must use a red edge of circular distance **at least 5**. The result is consistent with the conjectured value \(25\), but does not prove it for unrestricted colorings.
