REPORT:

**No counterexample was found. The \(4\times4\) construction is ruled out for every \(q=2^a\ge8\): every allowed table contains a \(5q\)-term zero sum.** The odd \(4\times6\) construction also failed on every vertex and every minimum-support table tested at \(q=9\), but it was not exhausted.

**Dyadic certificate.** Here \(D(G)=5q-5\), so the tested length \(10q-6\) is exactly \(5q+D(G)-1\). With \(h=q/2\), the possible margins are \(h\) times the 76 nonnegative four-vectors of sum 10 whose entries have the same parity. For each of the \(76^2=5{,}776\) margin pairs, the exact test was
\[
M(I,K)\ \ge\ R(I)+C(K)-5q \qquad\text{for all row and column subsets }I,K.
\]
Integral flow makes a passing pair sufficient. At \(q=8\), exhaustive subdivision closed all 62 initially unresolved symmetry classes in 3,802 nodes. Each certified box had one margin pair whose cuts passed throughout the box.

For all larger dyadic exponents, a second exhaustive run established that **every** integer table with entries at most 31 and total 305 admits margins \(16v,16w\) from the same list. It closed all 131 initially unresolved classes in 227,423 nodes. To transfer this result, set \(B_{ij}=\lfloor16M_{ij}/h\rfloor\). For \(h=8\), \(B\) totals 308; for \(h\ge16\), it totals at least \(304+160/h>304\). Reduce \(B\) entrywise to total 305. Its passing cuts scale by \(h/16\) to passing cuts for \(M\), with integer margins \(hv,hw\).

For a concrete check, the minimum over all 48,048 dyadic \(q=8\) vertices was **41 feasible margin pairs**, not zero. One minimizing table and a 40-term selection, in binary row and column order \(00,01,10,11\), are
\[
M=\begin{pmatrix}0&0&0&7\\4&7&7&0\\7&7&7&0\\7&7&7&7\end{pmatrix},
\qquad
X=\begin{pmatrix}0&0&0&0\\0&0&0&0\\6&5&5&0\\6&7&7&4\end{pmatrix}.
\]
The six coordinate sums of \(X\) are \((40,24,16,16;24,4)\), zero modulo \((8,8,8,8;4,4)\).

**Odd variant.** At \(q=9\), exact cuts used 216 row margins and 3,332 column margins. They ruled out every 85-term table on 11 or 12 occupied cells, and all tables on 127,200 of the 2,496,144 labelled 13-cell supports. All 27,457,584 vertices were ruled out, and their selections lift to every \(q=3^a\ge9\). Across those exponents, 2,489,376 of the 2,496,144 eleven-cell supports were fully certified. The remaining 6,768 supports lack a covering certificate; none yielded a table with all margin pairs infeasible.

The evidence is therefore against this transportation-table route, not a proof of the conjecture. The unresolved search space is in the odd variant, not the dyadic one.
