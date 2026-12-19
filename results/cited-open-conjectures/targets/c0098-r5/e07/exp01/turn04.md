REPORT:
**No counterexample at \(p=29\).** All 61 surviving ray-budget assignments force the axis fiber \(A\) to be an arithmetic progression. The restriction to at most two maximal fibers eliminates none. The exact slope intersections eliminate 10 assignments; chords to one marked maximal fiber eliminate the remaining 51. No full lift is needed.

| \(p\) | Raw profiles | Profiles after reserving outside costs | Budget assignments | After axis intersections | After marked-fiber chords |
|---:|---:|---:|---:|---:|---:|
| 23 | 185,928 | 2 | 2 | 2 | 0 |
| 29 | 4,605,120 | 56 | 61 | 51 | 0 |

Profile-first and budget-first enumerations agreed on the surviving counts. The \(p=23\) control recovered exactly profiles A and B from the research log.

Every \(p=29\) rejection has a **single tight ray** as a witness. Normalize \(A=\{0,1,2\}\) and its marked fiber to \(B_1=\{0,\ldots,b-1\}\). Tightness fixes the entire slope set \(C=B_1-A\). For \(t\ne0,1\), the possible heights after checking chords to both fibers are exactly
\[
I_t=\bigcap_{a\in A}(a+tC)\ \cap\!
    \bigcap_{y\in B_1}\bigl(y+(t-1)C\bigr).
\]
For \(b=2\), every \(I_t\) is empty. For \(b=3\), the only nonempty intersection is \(I_{15}=\{1\}\). Of the 51 assignments reaching this check, 21 require another fiber on a tight \(b=2\) ray, and 30 require another fiber of size at least two on a tight \(b=3\) ray.

Thus the proposed tight-ray test succeeds without even needing compatibility **between** rays. With the stated fiber and planar reductions, this excludes \(D\le29\) at \(p=29\); it does not settle the conjecture for larger primes.
