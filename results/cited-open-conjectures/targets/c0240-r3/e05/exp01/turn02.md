REPORT:

**No counterexample.** The Singer hyperplane construction gives a valid translate-intersecting family for every prime power \(q\) and every \(r\ge1\). It attains the conjectured density only at \((q,r)=(2,1)\) and falls strictly below it at every other parameter. This rules out the proposed construction, not the general conjecture.

The exact computation used \(D=\mathbb Z_n\setminus B\) and counted the shifts \(t\) satisfying \(H\cup K\subseteq D+t\) for holes of size at most \(r\). In all six cases the number of incompatible pairs was zero. The surplus is measured in family members, so a counterexample requires a **positive** entry.

| \(q\) | \(r\) | \(n\) | \(d=|D|\) | \(|\mathcal F|\) | Surplus \(|\mathcal F|-2^d\) |
|---:|---:|---:|---:|---:|---:|
| 2 | 1 | 7 | 3 | 8 | 0 |
| 3 | 1 | 13 | 4 | 14 | −2 |
| 4 | 1 | 21 | 5 | 22 | −10 |
| 2 | 2 | 31 | 15 | 497 | −32,271 |
| 3 | 2 | 121 | 40 | 7,382 | −1,099,511,620,394 |
| 2 | 3 | 127 | 63 | 341,504 | −9,223,372,036,854,434,304 |

**Replayable equality certificate.** In \(\mathbb Z_7\), take \(D=\{3,5,6\}\), \(B=\{0,1,2,4\}\), and all sets missing at most one point. The six ordered differences of distinct elements of \(D\) are precisely the six nonzero residues, so each of the 21 unordered point pairs lies in exactly one translate of \(D\). Thus every intersection contains a translate of \(B\), and the density is \(8/128=2^{-4}\), not greater.

**Why no untested parameter can win.** Two holes together contain at most \(2r\) projective points, whose representatives span a proper subspace of the \((2r+1)\)-dimensional vector space. They therefore lie in a hyperplane. By nondegeneracy of the field-trace pairing, every hyperplane is a multiplicative translate of the trace-zero hyperplane, hence a cyclic translate of \(D\). This proves compatibility exactly.

For the size comparison, put \(A=q^2+q+2\). Expanding \(A^r\) gives \(n+1=2+q+\cdots+q^{2r}\le A^r\). Also \(A\le2^{q+1}\), with equality only at \(q=2\): starting there, incrementing \(q\) less than doubles \(A\). Encoding each hole as a sorted list padded to length \(r\) gives
\[
|\mathcal F|=\sum_{i=0}^r\binom ni\le(n+1)^r\le 2^{(q+1)r^2}.
\]
But \(d=(q+1)\sum_{j=0}^{r-1}q^{2j}\ge(q+1)\sum_{j=0}^{r-1}(2j+1)=(q+1)r^2\), strictly for \(r\ge2\). At rank three, in particular, the family size grows as \(q^{18}/6\) while \(d\sim q^5\), so the deficit is asymptotic to the entire target \(2^d\).
