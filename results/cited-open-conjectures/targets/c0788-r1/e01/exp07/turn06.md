REPORT:

**No counterexample was found.** For every \(n\in\{9,15,21,27,33,39,45\}\), writing \(n=3m\), the exact search ruled out all of the following size-\(2n-1\) layouts in distinct stride-three cells: six full fibers minus one point; seven runs of lengths at least \(\lceil2m/3\rceil\); the seven-run \(3,2,2\) layout on three independent tags with color totals \(2,2,1\bmod 3\); and eight balanced runs with **arbitrary** tags, including the double-corner layouts. At \(n=45\) alone, the seven-long-run search covered **3,179,378,486,699,415** support-and-length layouts before symmetry reduction.

For runs on three independent tags, the table gives the run counts searched **exhaustively**, not merely sampled. Every entry had zero surviving layouts.

| \(n\) | Arbitrary positive lengths | Balanced lengths |
|---|---:|---:|
| 9 | 6–9 | 8–9 |
| 15, 21 | 6–12 | 8–12 |
| 27, 39 | 6–9 | 8–11 |
| 33 | 6–10 | 8–12 |
| 45 | 6–7 | 8–10 |

**Why offsets did not help:** Every completed layout already had either three whole fibers summing to zero or a count profile satisfying the length and projected-sum conditions with \(W=\sum_i k_i(L_i-k_i)\ge m-1\). In the latter case the attainable horizontal sums include \(B+3t\) for \(0\le t\le W\). Since \(3\mid B\), one of those sums is zero modulo \(3m\), whatever the offsets. Not one completed layout required a search over offsets.

As a direct check from the subset definition, the 29-point \(n=15\) control had exactly **319,400** zero-sum 15-element subsets. To rebuild it, index the tags \((r_c,t_c)=(0,0),(1,0),(0,1)\) by \(c=0,1,2\). For each \(z=0,1,2,3\), start a horizontal stride-three run at \((r_c+3((c+2z)\bmod5),\,t_c+3z)\) and give it length \(2+\mathbf1_{4c+z<5}\).

The evidence favors the conjecture over this construction: the proposed obstruction consistently failed before offsets mattered. The larger unfinished run ranges and sets outside these families remain unresolved.
