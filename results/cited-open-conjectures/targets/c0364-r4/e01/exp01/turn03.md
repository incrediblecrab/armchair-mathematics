REPORT:

No counterexample occurs in the specified ribbon family. Of **25,437** ribbon–content pairs screened, **448** had base LR coefficient three. Every one satisfies the quadratic law \(\binom{M+2}{2}\) for **all** \(M\ge1\).

| Rows \(r\) | Pairs screened | Base-three hits | Exact counts at consecutive scales \(M=1,2,\ldots\), for every hit |
|---:|---:|---:|---|
| 4 | 982 | 149 | 3, 6, 10, 15 |
| 5 | 4,600 | 293 | 3, 6, 10, 15, 21, 28 |
| 6 | 19,855 | 6 | 3, 6, 10, 15, 21, 28, 36, 45 |

The base screen used the ribbon Jacobi–Trudi determinant and Pieri’s rule. The stretched counts enumerated weakly increasing rows, enforcing strict column increase across each \(M\)-column overlap and the ballot condition on every reading-word prefix. One six-row hit has widths \((2,2,2,2,3,4)\), \(\lambda=(8,7,6,5,3,0)\), \(\mu=(5,5,5)\), and \(\nu=(10,9,8,7,6,4)\).

**Why the finite counts certify every scale:** The LR stretching function is polynomial. The ballot condition fixes the first row to all ones and leaves at most one free letter count in row two. Each row from 3 through \(r-1\) has at most two free counts, and the content fixes the last row. Each free count is at most \(4M\), so the polynomial has degree at most \(1+2(r-3)=2r-5\). For each \(r\), the table gives agreement with \(\binom{M+2}{2}\) at \(2r-4\) distinct scales, which forces polynomial identity. This rules out the proposed family as a source of counterexamples without settling the general conjecture.
