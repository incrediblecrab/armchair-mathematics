REPORT:

No counterexample: **every ordinary LR triple with a hook factor and base coefficient 3 has \(L(M)=\binom{M+2}{2}\) for all \(M\ge1\)**. Increasing the block height raises the rank without changing the stretching function. This rules out the hook construction, not counterexamples with other factors.

Exact ballot-tableau enumeration gave the following results for every \(t\in\{1,2,3,6\}\) in the proposed family:

| Components \(r\) | Hook parameter \(j\) | \(L(1),\ldots,L(5)\) |
|---|---|---|
| 4 | 1 or 2 | \(3,6,10,15,21\) |
| 5 | 1 or 3 | \(4,10,20,35,56\) |

Six unequal-width ribbon triples also matched their respective rows through \(M=4\). For an explicit rank-12 check, take \(\lambda=(3^3,2^3,1^3,0^3)\), \(\nu=(4^3,3^3,2^3,1^3)\), and \(\mu=(3,1^9)\). At \(M=3\), the non-1 counts in rows \(4,7,10\) were exactly the ten weak compositions of 3 into three parts, **each realized by one tableau**. For \(\mu=(2,1^{10})\), they were their coordinatewise complements in 3, again each realized once.

**All-scale certificate.** Write the hook as \((a,1^b)\). At base scale the non-1 letters must appear in reading order as \(2,3,\ldots,b+1\), so each row contains at most one, at its right end. Each lower row overlapping its predecessor needs one; in particular, no overlap can exceed one cell. Let \(v\) be the number of such rows and \(r\) the number of edge-connected components. The first nonempty row is all 1s. Of the other \(r-1\) component tops, any \(j=b-v\) may receive a non-1: filling the selected and forced cells in reading order satisfies both ballotness and column strictness. Thus \(L(1)=\binom{r-1}{j}\), which equals 3 only for \(r=4\) and \(j=1,2\).

At scale \(M\), the cumulative counts of \(2,\ldots,b+1\) after each row form a partition. Consecutive partitions interlace because each row is read largest letter first. Hence each row adds a horizontal strip to the final rectangle \((M^b)\), contributing at most \(M\) non-1s. Each forced row overlaps in \(M\) cells, so contributes exactly \(M\). Fix the three optional strip sizes \(x_1,x_2,x_3\). The strip chain determines the tableau, so its rectangular Kostka count bounds the fiber. Deleting the initial zero and the \(v\) full strips by Lemmas 4.1 and 4.3 leaves shape \((M^j)\) with content \(x\). This has at most one tableau: directly for \(j=1\), and by one-row duality (Lemma 4.2) for \(j=2\).

Every such vector occurs. For \(j=1\), sum \(x_i\) copies of the base tableau choosing top \(i\), where \(\sum_i x_i=M\). For \(j=2\), sum \(M-x_i\) copies of the base tableau omitting top \(i\), where \(\sum_i(M-x_i)=M\). Addition in row-count coordinates preserves the homogeneous ballot and column inequalities. Thus the stretched tableaux are in bijection with weak compositions of \(M\) into three parts, proving the triangular count rather than merely fitting it.
