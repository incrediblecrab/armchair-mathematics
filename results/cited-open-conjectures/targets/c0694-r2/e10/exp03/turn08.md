REPORT:

**No counterexample was found.** The \(n=16\) affine-coset marking hypothesis survives the tests: it produced a collision-free partial packing, but that packing covers exactly \(1/693\) of the odd permutations.

The construction assigned 3,600 of the 2,494,800 reduced variables. For each assigned coset \(S\), it selected the centers \(e\in S\) satisfying \(p(S)^e=(0\,1)\), extending the mark by \(L\)-equivariance. An independent endpoint check verified all \(3,600\cdot120=432,000\) incidences: no transported edge repeated in any reduced odd row. Thus **125,798,400 even centers gave 15,095,808,000 distinct odd products**. The Turn 7 construction, with `PCG64(160413)`, fully covered 39 of 40 requested rows. Row 37 stalled at the repair limit; that is not an impossibility certificate.

The exhaustive single-variable test ruled out exactly one mark on each of 1,512 variables and none on the other 2,493,288. For example, marking `012345687b9fdaec` with \((13\,14)\) forces the double coverage
\[
(2\,15)e=(3\,10)f=\texttt{ce5adf94b2637018},
\]
where \(e=\texttt{ce8adf94b2637015}\) and \(f=\texttt{ce56df94b2a37018}\). Each string lists the images of \(0,\ldots,15\) in hexadecimal; products act left to right. This rejects **that mark**, not the variable.

Neither the tetrad nor the structured-octad count projection gave a contradiction modulo \(5^6=15,625\). The marking strategy is therefore **locally viable**, but no table passed all reduced rows, and the computation does not decide the conjecture.
